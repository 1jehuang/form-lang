"""Resident openat2 cache routing and error precedence."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERROR(x, e) CHECK((x) == -1 && errno == (e))
static long scoped(const char *name, unsigned long flags, unsigned mode, unsigned long resolve) {
    unsigned long how[] = {flags, mode, resolve};
    return syscall(437, AT_FDCWD, name, how, sizeof how);
}
int main(void) {
    enum { XDEV = 1, BENEATH = 8, ROOTED = 16, CACHED = 32 };
    /* Keep a live reference throughout. Never assume a cold miss, symlink
       traversal or a walk through procfs can complete under RESOLVE_CACHED. */
    int pin = open("warm", O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(pin >= 0 && write(pin, "x", 1) == 1);
    int scopes[] = {CACHED, CACHED|XDEV, CACHED|XDEV|6|BENEATH, CACHED|XDEV|6|ROOTED};
    for (unsigned i = 0; i < sizeof scopes / sizeof scopes[0]; i++) {
        int fd = scoped("warm", O_NOATIME|O_CLOEXEC, 0, scopes[i]);
        char c;
        CHECK(fd >= 0 && fcntl(fd, F_GETFD) == FD_CLOEXEC);
        CHECK(read(fd, &c, 1) == 1 && c == 'x' && !close(fd));
        fd = scoped("warm", O_PATH|O_NOFOLLOW, 0, scopes[i]);
        CHECK(fd >= 0 && fcntl(fd, F_GETFL) == (O_PATH|O_NOFOLLOW) && !close(fd));
    }
    ERROR(scoped("new", O_CREAT|O_EXCL|O_RDWR, 0600, CACHED), EAGAIN);
    ERROR(scoped("warm", O_CREAT, 04755, CACHED), EAGAIN);
    ERROR(scoped("warm", O_WRONLY|O_TRUNC|O_NOATIME, 0, CACHED|XDEV), EAGAIN);
    ERROR(scoped(".", O_TMPFILE|O_RDWR, 0600, CACHED), EAGAIN);
    ERROR(scoped("warm", O_PATH|O_TRUNC, 0, CACHED), EINVAL);
    ERROR(scoped("warm", O_TRUNC, 0600, CACHED), EINVAL);
    ERROR(scoped("warm", O_TRUNC|(1UL << 48), 0, CACHED), EINVAL);
    ERROR(scoped("warm", O_TRUNC|0x80000000UL, 0, CACHED), EINVAL);
    ERROR(scoped("warm", O_CREAT|O_DIRECTORY, 0600, CACHED), EINVAL);
    ERROR(scoped(".", O_TMPFILE, 0600, CACHED), EINVAL);
    ERROR(scoped(".", (O_TMPFILE & ~O_DIRECTORY)|O_WRONLY, 0600, CACHED), EINVAL);
    ERROR(scoped(".", O_TMPFILE|O_RDWR|O_CREAT, 0600, CACHED), EINVAL);
    ERROR(scoped("warm", O_TRUNC, 0, CACHED|BENEATH|ROOTED), EINVAL);
    ERROR(scoped("warm", O_TRUNC, 0, CACHED|64), EINVAL);
    ERROR(scoped("warm", O_TRUNC, 0, CACHED|(1UL << 48)), EINVAL);
    int fd = open("new", O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(fd >= 0 && !close(fd));
    struct stat st;
    char c;
    CHECK(!fstat(pin, &st) && st.st_size == 1 && !close(pin));
    fd = open("warm", O_RDONLY);
    CHECK(fd >= 0 && read(fd, &c, 1) == 1 && c == 'x' && !close(fd));
    puts("cachescope ok");
    return 0;
}
'''
class CacheScope(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(output, b'cachescope ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                p = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                  '--elf', '/probe', binary, '--', '/probe', check=False)
                self.assertEqual((p.returncode, p.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output +
                                  b'\nForm Kernel: exit 0x0 \n'), p.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Open.form'
        plan = self.cwd / 'OpenHowFlow.form'
        code, flow = source.read_text(), plan.read_text()
        command = (FORM, '--proof-frame', source.name, frame)
        self.run_tool(*command)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('HowScopeChecked', 'policy = policy & 31', 'policy = policy & 30',
             'band policy (lit 0x1f)', 'band policy (lit 0x1e)'),
            ('HowScopeChecked', 'policy = policy & 31', 'policy = policy & 63',
             'band policy (lit 0x1f)', 'band policy (lit 0x3f)'),
            ('HowScopeChecked', 'v = flags & 0x400240', 'v = flags & 0x400040',
             'band flags (lit 0x400240)', 'band flags (lit 0x400040)'),
            ('HowScopeChecked', 'v = flags & 0x400240', 'v = flags & 0x240',
             'band flags (lit 0x400240)', 'band flags (lit 0x240)'),
            ('HowScopeChecked', 'v = flags & 0xffa0603c', 'v = flags & 0xffa4603c',
             'band flags (lit 0xffa0603c)', 'band flags (lit 0xffa4603c)'),
            ('CacheDecisionChecked', 'result = 0 -% 11', 'result = 0 -% 22',
             'let retry := ret (wrap z (lit 0xb))', 'let retry := ret (wrap z (lit 0x16))'),
            ('CacheDecisionChecked', 'if v == 3 goto invalid', 'if v == 3 goto retry',
             'eq access (lit 0x3) invalid', 'eq access (lit 0x3) retry'),
            ('CacheDecisionChecked', 'if v == 0x10040 goto invalid', 'if v == 0x10040 goto retry',
             '(lit 0x10040) invalid', '(lit 0x10040) retry'),
            ('CacheDecisionChecked', 'v = flags & 3\nif v == 0 goto invalid',
             'v = flags & 3\nif v == 0 goto retry', 'eq access z invalid', 'eq access z retry'),
            ('CacheDecisionChecked', 'v = flags & 0x10000\nif v == 0 goto invalid',
             'v = flags & 0x10000\nif v == 0 goto retry',
             '0x10000)) z invalid retry', '0x10000)) z retry retry'),
        ]
        for law, old, new, before, after in cases:
            with self.subTest(law=law, mutation=new):
                profile.write_bytes(original)
                self.assertEqual(code.count(old), 1)
                self.assertEqual(flow.count(before), 1)
                source.write_text(code.replace(old, new))
                plan.write_text(flow.replace(before, after))
                stale = self.run_tool(*command, check=False)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Open [0-9a-f]{64}$',
                                         b'module Open ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                failure = self.run_tool(*command, check=False)
                self.assertEqual(failure.returncode, 1)
                self.assertEqual(failure.stderr, f'declaration {law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
