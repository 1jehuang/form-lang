"""Character device metadata admission checks and a native/guest Linux ABI regression."""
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
#include <sys/syscall.h>
#include <sys/sysmacros.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int device(const char *path, unsigned expected) {
    struct stat s, f, at, l;
    struct statx x, y;
    int original = open(path, O_RDONLY | O_CLOEXEC);
    CHECK(original >= 0);
    int fd = dup(original);
    CHECK(fd >= 0 && close(original) == 0);
    CHECK(syscall(SYS_stat, path, &s) == 0);
    CHECK(syscall(SYS_lstat, path, &l) == 0);
    CHECK(syscall(SYS_fstat, fd, &f) == 0);
    CHECK(syscall(SYS_newfstatat, fd, "", &at, AT_EMPTY_PATH) == 0);
    CHECK(syscall(SYS_statx, AT_FDCWD, path, 0, STATX_BASIC_STATS, &x) == 0);
    CHECK(syscall(SYS_statx, fd, "", AT_EMPTY_PATH, STATX_BASIC_STATS, &y) == 0);
    CHECK(S_ISCHR(s.st_mode) && s.st_size == 0 && s.st_ino && s.st_nlink == 1);
    CHECK(major(s.st_rdev) == 1 && minor(s.st_rdev) == expected);
    const struct stat *stats[] = {&l, &f, &at};
    for (int i = 0; i < 3; ++i) {
        const struct stat *p = stats[i];
        CHECK(p->st_mode == s.st_mode && p->st_ino == s.st_ino && p->st_dev == s.st_dev);
        CHECK(p->st_rdev == s.st_rdev && p->st_nlink == s.st_nlink && p->st_size == 0);
    }
    const struct statx *extended[] = {&x, &y};
    for (int i = 0; i < 2; ++i) {
        const struct statx *p = extended[i];
        CHECK((p->stx_mask & STATX_BASIC_STATS) == STATX_BASIC_STATS);
        CHECK(p->stx_mode == s.st_mode && p->stx_ino == s.st_ino);
        CHECK(p->stx_size == 0 && p->stx_nlink == s.st_nlink);
        CHECK(p->stx_dev_major == major(s.st_dev) && p->stx_dev_minor == minor(s.st_dev));
        CHECK(p->stx_rdev_major == 1 && p->stx_rdev_minor == expected);
    }
    CHECK(syscall(SYS_fstat, fd, (void *)1) == -1 && errno == EFAULT);
    CHECK(close(fd) == 0);
    CHECK(syscall(SYS_fstat, fd, &f) == -1 && errno == EBADF);
    printf("%s %u:%u\n", path, major(s.st_rdev), minor(s.st_rdev));
    return 0;
}
int main(void) {
    const char *paths[] = {"/dev/null", "/dev/zero", "/dev/full", "/dev/random", "/dev/urandom"};
    const unsigned minors[] = {3, 5, 7, 8, 9};
    for (int i = 0; i < 5; ++i) {
        int rc = device(paths[i], minors[i]);
        if (rc) return rc;
    }
    return 0;
}
'''


class StatDevice(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def native(self):
        (self.cwd / 'probe.c').write_text(PROBE)
        binary = self.cwd / 'statdevice'
        self.run_tool('cc', '-O2', '-x', 'c', self.cwd / 'probe.c', '-o', binary)
        native = self.run_tool(binary).stdout
        self.assertEqual(native, b'/dev/null 1:3\n/dev/zero 1:5\n/dev/full 1:7\n/dev/random 1:8\n/dev/urandom 1:9\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                       '--elf', '/statdevice', binary, '--', '/statdevice', check=False)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Stat.form'
        code = source.read_bytes()

        def check():
            return self.run_tool(FORM, '--proof-frame', 'Stat.form', frame, check=False)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        flow = self.cwd / 'StatFlow.form'
        marker = b'def StatDeviceGuard : Prop :='
        plan, law = flow.read_bytes().split(marker)
        guards = [
            (b'if nr == 262 goto classify', b'if nr == 261 goto classify',
             b'eq nr (lit StatWordNewfstatat) choose', b'eq nr (lit 0x105) choose'),
            (b'if kind == 17 goto zeroPath', b'if kind == 16 goto zeroPath',
             b'eq kind (lit 0x11) (ret zeroPath)', b'eq kind (lit 0x10) (ret zeroPath)'),
            (b'if kind != 4 goto other', b'if kind != 5 goto other',
             b'eq kind (lit 0x4) (read64 entry', b'eq kind (lit 0x5) (read64 entry'),
            (b'p = load64 entry 8', b'p = load64 entry 16',
             b'read64 entry (lit StatWordEight) (fun (tag', b'read64 entry (lit 0x10) (fun (tag'),
            (b'if p == 0 goto urandom', b'if p != 0 goto urandom',
             b'(ret urandomPath) (ret randomPath)', b'(ret randomPath) (ret urandomPath)'),
        ]
        numbers = [
            (b'if kind != 0x2000 goto other', b'if kind != 0x8000 goto other',
             b'eq kind (lit StatWordChar) (read64 node', b'eq kind (lit 0x8000) (read64 node'),
            (b'p = load64 node 8', b'p = load64 node 16',
             b'read64 node (lit StatWordEight) (fun (symbol', b'read64 node (lit 0x10) (fun (symbol'),
            (b'return 0x108', b'return 0x109',
             b'eq symbol randomPath (ret (lit 0x108))', b'eq symbol randomPath (ret (lit 0x109))'),
        ]
        for before, after, old, new in guards + numbers:
            failed = b'StatDeviceGuardChecked' if (before, after, old, new) in guards else b'StatDeviceNumberChecked'
            with self.subTest(mutation=after):
                self.assertEqual(plan.count(old), 1)
                flow.write_bytes(plan.replace(old, new) + marker + law)
                self.assertEqual(code.count(before), 1)
                source.write_bytes(code.replace(before, after))
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 b'declaration ' + failed + b' failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
