"""Connected UNIX datagram handle comparisons and repinned dispatch controls."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#include <sys/socket.h>
#include <sys/un.h>
#include <stddef.h>
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
static int endpoint(void) { return socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0); }
int main(void) {
    int a = endpoint(), b = endpoint();
    CHECK(a >= 0 && b >= 0);
    struct sockaddr_un x = {.sun_family = AF_UNIX}, y = x;
    int n = snprintf(x.sun_path + 1, 80, "post-%d-a", getpid());
    y = x;
    y.sun_path[n] = 'b';
    socklen_t len = offsetof(struct sockaddr_un, sun_path) + n + 1;
    CHECK(!bind(a, (void *)&x, len) && !bind(b, (void *)&y, len));
    CHECK(!connect(a, (void *)&y, len) && !connect(b, (void *)&x, len));
    int d = dup(b);
    CHECK(d >= 0 && !close(b));
    struct pollfd p = {d, POLLIN | POLLOUT, 0};
    CHECK(poll(&p, 1, 0) == 1 && p.revents == POLLOUT);
    CHECK(write(a, "abc", 3) == 3);
    CHECK(poll(&p, 1, 0) == 1 && p.revents == (POLLIN | POLLOUT));
    char buf[2];
    CHECK(pwrite(d, "x", 1, 0) == -1 && errno == ESPIPE);
    CHECK(pread(d, buf, 2, 0) == -1 && errno == ESPIPE);
    CHECK(lseek(d, 0, SEEK_SET) == -1 && errno == ESPIPE);
    CHECK(read(d, buf, 2) == 2 && buf[0] == 'a' && buf[1] == 'b');
    CHECK(read(d, buf, 2) == -1 && errno == EAGAIN);
    CHECK(poll(&p, 1, 0) == 1 && p.revents == POLLOUT);
    CHECK(write(d, "z", 1) == 1 && read(a, buf, 2) == 1 && buf[0] == 'z');
    CHECK(!close(d));
    b = endpoint();
    CHECK(b >= 0 && !bind(b, (void *)&y, len));
    CHECK(!close(b) && !close(a));
    puts("post handles");
    return 0;
}
'''


class PostHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'posthandles'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'post handles\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/posthandles', binary, '--', '/posthandles'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_dispatch(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'
        cases = (
            ('Fd', 'Slot', 'fdDrop', 'HandleCloseChecked',
             '24 goto postClose', '25 goto postClose', '0x18) (postClose', '0x19) (postClose'),
            ('Fd', 'FileIO', 'fdTransfer_start', 'HandleTransferChecked',
             '24 goto postIO', '25 goto postIO', '0x18) (route post)', '0x19) (route post)'),
            ('Poll', 'Poll', 'fdReady', 'HandleReadinessChecked',
             '24 goto postReady', '25 goto postReady', '0x18) (post desc', '0x19) (post desc'),
        )
        for module, flow, segment, law, before, after, old, new in cases:
            source = self.cwd / (module + '.form')
            plan = self.cwd / (flow + 'Flow.form')
            code, model = source.read_text(), plan.read_text()

            def check():
                return subprocess.run([FORM, '--proof-frame', source.name, frame],
                                      cwd=self.cwd, capture_output=True, timeout=45)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            self.assertEqual(code.count(before), 1)
            self.assertEqual(model.count(old), 1)
            source.write_text(code.replace(before, after))
            for coordinated in (False, True):
                with self.subTest(before=before, coordinated=coordinated):
                    if coordinated:
                        plan.write_text(model.replace(old, new))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    tag = b'module ' + module.encode() + b' '
                    updated, n = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], pinned)
                    self.assertEqual(n, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    target = law if coordinated else 'ArchFlow_' + segment
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration {target} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            profile.write_bytes(pinned)
            source.write_text(code)
            plan.write_text(model)


if __name__ == '__main__':
    unittest.main()
