"""Linux io_uring setup and alias lifetimes."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/io_uring.h>
#include <poll.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { dprintf(2, "line %d errno %d\n", __LINE__, errno); _exit(1); } } while (0)
#define SETUP(n) syscall(SYS_io_uring_setup, n, &p)
static volatile unsigned *view(int fd, long off) {
    void *p = mmap(NULL, 4096, PROT_READ|PROT_WRITE, MAP_SHARED|MAP_POPULATE, fd, off);
    CHECK(p != MAP_FAILED);
    return p;
}
int main(void) {
    struct io_uring_params p = {0};
    CHECK(SETUP(0) == -1 && errno == EINVAL);
    p.flags = 1u << 31;
    CHECK(SETUP(1) == -1 && errno == EINVAL);
    p.flags = 0;
    p.resv[2] = 1;
    CHECK(SETUP(1) == -1 && errno == EINVAL);
    p.resv[2] = 0;
    int fd = SETUP(33);
    CHECK(fd >= 0 && p.sq_entries == 64 && p.cq_entries == 128 && (p.features & 9) == 9);
    CHECK(fcntl(fd,F_GETFD) == FD_CLOEXEC);
    volatile unsigned *s = view(fd, IORING_OFF_SQ_RING), *c = view(fd, IORING_OFF_CQ_RING);
    volatile unsigned *q = view(fd, IORING_OFF_SQES);
    CHECK(s[p.sq_off.ring_mask/4] == 63 && c[p.cq_off.ring_mask/4] == 127);
    CHECK(s[p.sq_off.ring_entries/4] == 64 && c[p.cq_off.ring_entries/4] == 128);
    CHECK(!s[p.sq_off.head/4] && !c[p.cq_off.tail/4] && !q[1023]);
    struct pollfd f = {fd, POLLIN|POLLOUT, 0};
    CHECK(poll(&f, 1, 0) == 1 && f.revents == POLLOUT);
    unsigned i = p.sq_off.array/4 + 63;
    s[i] = 31;
    CHECK(c[i] == 31);
    q[1023] = 42;
    int copy = dup(fd);
    CHECK(copy >= 0 && close(fd) == 0);
    f.fd = copy;
    CHECK(poll(&f, 1, 0) == 1 && f.revents == POLLOUT);
    CHECK(close(copy) == 0 && munmap((void*)s,4096) == 0);
    p = (struct io_uring_params){0};
    fd = SETUP(33);
    CHECK(fd >= 0);
    s = view(fd, IORING_OFF_SQ_RING);
    volatile unsigned *r = view(fd, IORING_OFF_SQES);
    CHECK(!s[i] && !r[1023] && c[i] == 31 && q[1023] == 42);
    CHECK(munmap((void*)c,4096) == 0 && munmap((void*)q,4096) == 0);
    CHECK(close(fd) == 0);
    for (int j=0; j<20; ++j) {
        p = (struct io_uring_params){0};
        fd = SETUP(1);
        CHECK(fd >= 0 && p.sq_entries == 1);
        q = view(fd, IORING_OFF_SQES);
        CHECK(!q[0]);
        q[0] = 123;
        CHECK(close(fd) == 0 && munmap((void*)q,4096) == 0);
    }
    CHECK(write(1,"ring\n",5) == 5);
    return 0;
}
'''


class RingState(unittest.TestCase):
    def reference(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        binary = self.cwd / 'ringstate'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), timeout=30, check=True)
        native = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'ring\n'), native.stderr)
        return binary, native.stdout

    def test_native(self):
        self.reference()

    def test_repinned(self):
        """Change both implementation and CPS. The independent law must still fail."""
        from hashlib import sha256
        import re
        here = Path(__file__).resolve().parent
        form = here.parents[1] / 'form'
        arch = (here / 'Architecture.form').read_text()
        src = (here / 'Ring.form').read_text()
        flow = (here / 'RingStateFlow.form').read_text()
        cases = [
            ('n > 64', 'n > 65', 'lt (lit 0x40) (band', 'lt (lit 0x41) (band', 'RingBounded'),
            ('v = load64 h 16', 'v = load64 h 24', 'read64 h (lit 0x10)', 'read64 h (lit 0x18)', 'RingReusable'),
            ('if n != 4096', 'if n != 8192', 'eq n (lit 0x1000)', 'eq n (lit 0x2000)', 'RingMapOnly'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            cwd = Path(tmp)
            for path in here.glob('*.form'):
                if path.stem not in ('Architecture', 'Ring', 'RingStateFlow'):
                    (cwd / path.name).write_bytes(path.read_bytes())
            for old, new, before, after, law in cases:
                with self.subTest(law=law):
                    self.assertEqual(src.count(old), 1)
                    self.assertEqual(flow.count(before), 1)
                    (cwd / 'Ring.form').write_text(src.replace(old, new))
                    (cwd / 'RingStateFlow.form').write_text(flow.replace(before, after))
                    digest = sha256()
                    # Same dependency request batches as linked.closure.
                    loaded = {}

                    def visit(name):
                        if name in seen:
                            return
                        seen.add(name)
                        if name in loaded:
                            for dep in loaded[name]:
                                visit(dep)
                            return
                        data = (cwd / (name + '.form')).read_bytes()
                        digest.update(name.encode() + b'\0' + data + b'\0')
                        loaded[name] = re.findall(r'(?m)^import (\w+)$', data.decode())

                    while True:
                        count = len(loaded)
                        seen = set()
                        visit('Ring')
                        if len(loaded) == count:
                            break
                    (cwd / 'Architecture.form').write_text(re.sub(
                        r'module Ring [a-f0-9]+', 'module Ring ' + digest.hexdigest(), arch))
                    result = subprocess.run([form, '--proof-frame', 'Ring.form', 'out.frame'],
                                            cwd=cwd, text=True, capture_output=True, timeout=600)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(f'declaration {law} failed type checking', result.stderr + result.stdout)

    def test_guest(self):
        binary, native = self.reference()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ringstate', binary, '--', '/ringstate'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
