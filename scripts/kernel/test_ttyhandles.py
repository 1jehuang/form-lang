"""PTY descriptor dispatch: native differential and coordinated mutation tests."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from mutation_plan import check_dispatch

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ioctl.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(x,e) do { errno = 0; CHECK((x) == -1 && errno == (e)); } while (0)
int main(void) {
    int m = open("/dev/ptmx", O_RDWR|O_NOCTTY), n = 0, one = 1;
    CHECK(m >= 0 && !ioctl(m, TIOCSPTLCK, &n));
    int s = ioctl(m, TIOCGPTPEER, O_RDWR|O_NOCTTY);
    CHECK(s >= 0);
    int a = dup(m), b = dup(s);
    CHECK(a >= 0 && b >= 0);
    CHECK(!ioctl(a, FIOCLEX) && fcntl(a, F_GETFD) == FD_CLOEXEC && !fcntl(m, F_GETFD));
    CHECK(!ioctl(a, FIONCLEX) && !fcntl(a, F_GETFD));
    CHECK(!ioctl(b, FIONBIO, &one) && (fcntl(s, F_GETFL) & O_NONBLOCK));
    CHECK(!close(m) && !close(s));
    FAIL(ioctl(m, FIONREAD, &n), EBADF);
    char buf[4];
    FAIL(pread(a, buf, 1, 0), ESPIPE);
    FAIL(pwrite(b, "x", 1, 0), ESPIPE);
    FAIL(ioctl(b, FIONREAD, (void *)1), EFAULT);
    CHECK(write(b, "x", 1) == 1);
    struct pollfd p = {a, POLLIN, 0};
    CHECK(poll(&p, 1, 1000) == 1 && !ioctl(a, FIONREAD, &n) && n == 1);
    CHECK(read(a, buf, 1) == 1 && buf[0] == 'x');
    CHECK(write(a, "y\n", 2) == 2);
    p.fd = b;
    CHECK(poll(&p, 1, 1000) == 1 && !ioctl(b, FIONREAD, &n) && n == 2);
    CHECK(read(b, buf, 2) == 2 && buf[0] == 'y' && buf[1] == '\n');
    CHECK(!close(a) && read(b, buf, 1) == 0 && !close(b));
    puts("ttyhandles");
    return 0;
}
'''

class TtyHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'ttyhandles'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'ttyhandles\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttyhandles', binary, '--', '/ttyhandles'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=180)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_dispatch(self):
        cases = (
            ('Fd', 'Slot', 'fdDrop', 'HandleCloseChecked',
             '20 goto ttyRelease', '22 goto ttyRelease', '0x14) (tty d finish)', '0x16) (tty d finish)'),
            ('Fd', 'FileIO', 'fdTransfer_start', 'HandleTransferChecked',
             '21 goto ttyIO', '22 goto ttyIO', '0x15) (route tty)', '0x16) (route tty)'),
            ('Fd', 'Fd', 'fdCall_controlIO', 'TtyDispatchChecked',
             '20 goto ttyControl', '22 goto ttyControl', '0x14) (tty desc cmd', '0x16) (tty desc cmd'),
        )
        check_dispatch(self, HERE, FORM, cases)


if __name__ == '__main__':
    unittest.main()
