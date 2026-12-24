"""Scoped open admission, forwarding, and repinned proof regressions."""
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
static int dir;
static long scoped(const char *name, unsigned long flags, unsigned long mode, unsigned long scope) {
    unsigned long h[] = {flags, mode, scope};
    return syscall(437, dir, name, h, sizeof h);
}
int main(int argc, char **argv) {
    (void)argv;
    CHECK(!mkdir("scope", 0700));
    dir = open("scope", O_PATH|O_DIRECTORY);
    CHECK(dir >= 0);
    ERROR(scoped("missing", O_PATH, 0, 1UL << 48), EINVAL);
    ERROR(scoped("missing", O_PATH, 0, 31), EINVAL);
    ERROR(scoped("missing", O_PATH|O_TRUNC, 0, 6), EINVAL);
    ERROR(scoped("missing", O_RDONLY, 0600, 2), EINVAL);
    ERROR(scoped("missing", O_PATH, 0, 9), ENOENT);
    ERROR(scoped("missing", O_CREAT, 0600, 32), EAGAIN);
    /* Only the guest guarantees a resident negative lookup. */
    if (argc > 1) ERROR(scoped("missing", O_PATH, 0, 32), ENOENT);
    int make = O_CREAT|O_EXCL|O_RDWR|O_CLOEXEC;
    int fd = scoped("item", make, 0600, 14);
    CHECK(fd >= 0 && fcntl(fd, F_GETFD) == FD_CLOEXEC && !close(fd));
    ERROR(scoped("item", make, 0600, 8), EEXIST);
    ERROR(scoped("/item", make, 0600, 8), EXDEV);
    CHECK(!symlink("item", "scope/ref"));
    ERROR(scoped("ref", O_PATH, 0, 4), ELOOP);
    ERROR(scoped("ref", O_RDONLY|O_NOFOLLOW, 0, 2), ELOOP);
    for (int scope = 0; scope <= 23; ++scope) {
        const char *name = scope & 16 ? "/item" : "item";
        fd = scoped(name, O_PATH|O_CLOEXEC, 0, scope);
        CHECK(fd >= 0 && fcntl(fd, F_GETFL) == O_PATH && !close(fd));
        fd = scoped(name, O_PATH|O_NOFOLLOW, 0, scope);
        CHECK(fd >= 0 && fcntl(fd, F_GETFL) == (O_PATH|O_NOFOLLOW) && !close(fd));
    }
    ERROR(scoped("ref", O_PATH, 0, 24), EINVAL);
    fd = openat(dir, "ref", O_PATH|O_TRUNC);
    CHECK(fd >= 0 && !close(fd) && !close(dir));
    puts("openpolicy ok");
    return 0;
}
'''
class OpenPolicy(unittest.TestCase):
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
        self.assertEqual(output, b'openpolicy ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                p = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                  '--elf', '/probe', binary, '--', '/probe', 'strict', check=False)
                self.assertEqual((p.returncode, p.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output +
                                  b'\nForm Kernel: exit 0x0 \n'), p.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        cases = [
            ('Open', 'OpenHowFlow', 'HowScopeChecked', 'v = policy & 32', 'v = policy & 33',
             'band policy (lit 0x20)', 'band policy (lit 0x21)'),
            ('Open', 'OpenHowFlow', 'HowScopeChecked', 'if policy > 63', 'if policy > 127',
             'lt (lit 0x3f) policy', 'lt (lit 0x7f) policy'),
            ('Open', 'OpenHowFlow', 'HowScopeChecked', 'if v == 24 goto invalid', 'if v == 16 goto invalid',
             'policy (lit 0x18)) (lit 0x18) invalid', 'policy (lit 0x18)) (lit 0x10) invalid'),
            ('Open', 'OpenHowFlow', 'HowScopeChecked', 'dir b flags mode policy', 'dir b flags mode 0',
             'openFile dir b flags mode (band policy (lit 0x1f))', 'openFile dir b flags mode z'),
            ('Open', 'OpenFlow', 'WalkScopeChecked', 'fsPath dir path scope', 'fsPath dir path 0',
             'resolve dir path (shl scope (lit 0x8))', 'resolve dir path z'),
            ('Open', 'OpenFlow', 'WalkScopeChecked', 'fsNoFollow dir path scope', 'fsNoFollow dir path 0',
             'noFollow dir path (shl scope (lit 0x8))', 'noFollow dir path z'),
            ('Fd', 'FdFlow', 'LegacyZeroChecked', 'fdOpen num b c d 0', 'fdOpen num b c d 4',
             'openFile num b c d (lit 0x0)', 'openFile num b c d (lit 0x4)'),
            ('Fd', 'FdFlow', 'LegacyZeroChecked', 'fdOpen 0xffffff9c a b c 0', 'fdOpen 0xffffff9c a b c 8',
             '(lit 0x0) finish)', '(lit 0x8) finish)'),
        ]
        for root in ('Open', 'Fd'):
            source = self.cwd / (root + '.form')
            code = source.read_text()
            command = (FORM, '--proof-frame', source.name, frame)
            self.run_tool(*command)
            good = frame.read_bytes()
            self.assertTrue(good)
            for owner, module, law, old, new, before, after in cases:
                if owner != root:
                    continue
                with self.subTest(mutation=new):
                    plan = self.cwd / (module + '.form')
                    flow = plan.read_text()
                    self.assertEqual(code.count(old), 1)
                    shared = old.startswith('fdOpen 0xffffff9c')
                    self.assertEqual(flow.count(before), 3 if shared else 1)
                    try:
                        source.write_text(code.replace(old, new))
                        plan.write_text(flow.replace(before, after, 2 if shared else 1))
                        stale = self.run_tool(*command, check=False)
                        self.assertEqual(stale.returncode, 1)
                        digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                              rb'([0-9a-f]{64})\n', stale.stderr)
                        self.assertIsNotNone(digest, stale.stderr)
                        self.assertEqual(frame.read_bytes(), good)
                        key = b'module ' + root.encode() + b' '
                        updated, count = re.subn(rb'(?m)^' + key + rb'[0-9a-f]{64}$', key + digest[1], original)
                        self.assertEqual(count, 1)
                        profile.write_bytes(updated)
                        failure = self.run_tool(*command, check=False)
                        self.assertEqual(failure.returncode, 1)
                        self.assertEqual(failure.stderr, f'declaration {law} failed type checking\n'.encode())
                        self.assertEqual(frame.read_bytes(), good)
                    finally:
                        source.write_text(code)
                        plan.write_text(flow)
                        profile.write_bytes(original)


if __name__ == '__main__':
    unittest.main()
