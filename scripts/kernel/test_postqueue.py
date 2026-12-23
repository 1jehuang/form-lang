"""Unix datagram queue comparison and implementation-linked guard regressions."""
import shutil
import re
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / "form"
KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) {fprintf(stderr,"line %d errno %d\n", __LINE__, errno); return 1;} } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
#include <sys/socket.h>
#include <sys/un.h>
#define N 12
static int endpoint(struct sockaddr_un *addr, char tag) {
    int fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0);
    addr->sun_family = AF_UNIX;
    addr->sun_path[1] = tag;
    memcpy(addr->sun_path + 2, "post", 4);
    int pid = getpid();
    memcpy(addr->sun_path + 6, &pid, 4);
    return fd >= 0 && !bind(fd, (void *)addr, N) ? fd : -1;
}
int main(void) {
    struct sockaddr_un r = {0}, a = {0}, b = {0}, from = {0};
    int rx = endpoint(&r, 'R'), x = endpoint(&a, 'A'), y = endpoint(&b, 'B');
    CHECK(rx >= 0 && x >= 0 && y >= 0);
    CHECK(!connect(x, (void *)&r, N));
    char buf[4096], data[4096];
    memset(data, 0x5a, sizeof(data));
    CHECK(send(x, data, sizeof(data), 0) == 4096);
    CHECK(!close(x));
    CHECK(sendto(y, "b", 1, 0, (void *)&r, N) == 1);
    CHECK(sendto(y, "", 0, 0, (void *)&r, N) == 0);
    struct pollfd p = {rx, POLLIN, 0};
    CHECK(poll(&p, 1, 0) == 1 && (p.revents & POLLIN));
    socklen_t n = sizeof(from);
    CHECK(recvfrom(rx, buf, 3, MSG_PEEK, (void *)&from, &n) == 3);
    CHECK(n == N && !memcmp(&from, &a, N) && !memcmp(buf, data, 3));
    n = sizeof(from);
    CHECK(recvfrom(rx, buf, sizeof(buf), 0, (void *)&from, &n) == 4096);
    CHECK(n == N && !memcmp(&from, &a, N) && !memcmp(buf, data, sizeof(buf)));
    n = sizeof(from);
    CHECK(recvfrom(rx, buf, 1, 0, (void *)&from, &n) == 1 && buf[0] == 'b');
    CHECK(n == N && !memcmp(&from, &b, N));
    CHECK(recv(rx, buf, 1, MSG_PEEK) == 0 && recv(rx, buf, 1, 0) == 0);
    CHECK(poll(&p, 1, 0) == 0);
    ERR(recv(rx, buf, 1, 0), EAGAIN);
    CHECK(!connect(y, (void *)&r, N));
    for (int i = 0; i < 18; i++) {
        data[0] = i;
        CHECK(send(y, data, 1, 0) == 1);
        CHECK(recv(rx, buf, 1, 0) == 1 && buf[0] == i);
    }
    CHECK(!close(y) && !close(rx));
    puts("snapshot peek fifo wrap");
    return 0;
}
'''

class PostQueue(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'postqueue'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'snapshot peek fifo wrap\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/postqueue', binary, '--', '/postqueue'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_packets(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'PostQueue', 'PostQueueFlow', 'PostQueueLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'PostQueue.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, old, new in (
                ('PostAdmissionChecked', 'bytes > 4096', 'bytes > 4097', 'lt (lit 0x1000) bytes', 'lt (lit 0x1001) bytes'),
                ('PostAdmissionChecked', 'if x != p goto denied', 'if x != x goto denied', 'eq id live', 'eq id id'),
                ('PostBoundsChecked', 'depth >= 8', 'depth >= 9', 'lt depth (lit 0x8) (', 'lt depth (lit 0x9) ('),
                ('PostBoundsChecked', 'len > 111', 'len > 112', 'lt (lit 0x6f) len', 'lt (lit 0x70) len'),
                ('PostConsumeChecked', 'opts & 2', 'opts & 4', 'band opts (lit 0x2)', 'band opts (lit 0x4)'),
                ('PostPublishChecked', 'p + 144', 'p + 145', 'plus slot (lit 0x90)', 'plus slot (lit 0x91)'),
                ('PostPublishChecked', 'store64 dst depth 32', 'store64 dst depth 24',
                 'write64 dst (lit 0x20)', 'write64 dst (lit 0x18)'),
            ):
                with self.subTest(declaration=declaration, mutation=after):
                    profile.write_bytes(pinned)
                    laws = (HERE / 'PostQueueLaw.form').read_text()
                    (root / 'PostQueueLaw.form').write_text(laws)
                    source = (HERE / 'PostQueue.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'PostQueue.form').write_text(source.replace(before, after))
                    plan = (HERE / 'PostQueueFlow.form').read_text()
                    if old:
                        self.assertEqual(plan.count(old), 1)
                        plan = plan.replace(old, new)
                    (root / 'PostQueueFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module PostQueue [0-9a-f]{64}$',
                                             b'module PostQueue ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)

                    # Positive control: omit just the failing theorem in the
                    # disposable copy. Its mutated procedure and plan must agree.
                    reduced, count = re.subn(r'(?ms)^theorem ' + declaration + r' .*?(?=^#|^def |\Z)', '', laws)
                    self.assertEqual(count, 1)
                    (root / 'PostQueueLaw.form').write_text(reduced)
                    control = re.sub(rb'(?m)^law ' + declaration.encode() + rb' .*\n', b'', pinned)
                    profile.write_bytes(control)
                    stale = check()
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_bytes(re.sub(rb'(?m)^module PostQueue [0-9a-f]{64}$',
                                               b'module PostQueue ' + digest[1], control))
                    accepted = check()
                    self.assertEqual(accepted.returncode, 0, accepted.stderr)
                    frame.write_bytes(good)


if __name__ == '__main__':
    unittest.main()
