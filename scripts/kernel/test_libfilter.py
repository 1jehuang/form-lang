"""Stock dynamic libseccomp. Native only: python3 test_libfilter.py LibFilter.test_native"""
import os
from pathlib import Path
import platform
import struct
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'getppid=13 dup(1)=1 dup(2)=allowed close=0 mode=2\n'
PROBE = r'''
#include <errno.h>
#include <seccomp.h>
#include <stdio.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); return 1; } } while (0)

int main(int argc, char **argv) {
    scmp_filter_ctx ctx = seccomp_init(SCMP_ACT_ALLOW);
    CHECK(ctx);
    CHECK(seccomp_rule_add(ctx, SCMP_ACT_ERRNO(EACCES), SCMP_SYS(getppid), 0) == 0);
    CHECK(seccomp_rule_add(ctx, SCMP_ACT_ERRNO(EPERM), SCMP_SYS(dup), 1,
                           SCMP_A0(SCMP_CMP_EQ, 1)) == 0);
    if (argc == 2) {
        CHECK(seccomp_export_bpf(ctx, STDOUT_FILENO) == 0);
        seccomp_release(ctx);
        return 0;
    }
    CHECK(seccomp_load(ctx) == 0);
    seccomp_release(ctx);
    CHECK(syscall(SYS_getppid) == -1 && errno == EACCES);
    int parent_error = errno;
    CHECK(syscall(SYS_dup, 1UL) == -1 && errno == EPERM);
    int dup_error = errno;
    long fd = syscall(SYS_dup, 2UL);
    CHECK(fd >= 0);
    int closed = close(fd);
    CHECK(closed == 0);
    int mode = prctl(PR_GET_SECCOMP, 0UL, 0UL, 0UL, 0UL);
    CHECK(mode == 2);
    printf("getppid=%d dup(1)=%d dup(2)=allowed close=%d mode=%d\n",
           parent_error, dup_error, closed, mode);
    return 0;
}
'''


@unittest.skipUnless((platform.system(), platform.machine()) == ('Linux', 'x86_64'),
                     'Linux x86-64 only')
class LibFilter(unittest.TestCase):
    def check_payload(self, data):
        self.assertEqual(len(data) % 8, 0)
        rows = list(struct.iter_unpack('<HBBI', data))
        self.assertTrue(1 <= len(rows) <= 4096)
        self.assertEqual(rows[-1][0], 6)
        for pc, (op, jt, jf, k) in enumerate(rows):
            if op == 0x20:
                self.assertIn(k, range(0, 64, 4))
            elif op == 5:
                self.assertLess(pc + 1 + k, len(rows))
            elif op in (0x15, 0x25, 0x35, 0x45):
                self.assertLess(pc + 1 + max(jt, jf), len(rows))
            elif op == 6:
                self.assertIn(k >> 16, (0, 0x8000, 5, 0x7fff))
            else:
                self.assertIn(op, (0, 0x80, 0x54, 0x44, 0xa4))

    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.binary = self.cwd / 'libfilter'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', self.binary,
                        '-Wl,-Bdynamic', '-lseccomp'], cwd=self.cwd, input=PROBE.encode(),
                       check=True, timeout=30)
        options = dict(cwd=self.cwd, env={}, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=10)
        exported = subprocess.run([self.binary, 'export'], **options)
        self.assertEqual(exported.returncode, 0, exported.stderr)
        self.check_payload(exported.stdout)
        # Only this short-lived subprocess installs the filter, regardless of inherited mode.
        result = subprocess.run([self.binary], **options)
        self.assertEqual((result.returncode, result.stdout), (0, EXPECTED), result.stderr)
        return result.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        import test_machine
        native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.args = [KERNEL, backend, '--report', '--memory', '256']
                test_machine.FormApplications.elf(self, '/libfilter', self.binary)
                result = subprocess.run([*self.args, '--', '/libfilter'], cwd=self.cwd,
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
