"""Active PTY metadata admission checks and a native/guest Linux ABI regression."""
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
#include <sys/ioctl.h>
static int endpoint(int fd, const char *path, unsigned maj, unsigned min) {
    struct stat f, s, a;
    struct statx x;
    CHECK(syscall(SYS_fstat, fd, &f) == 0);
    CHECK(syscall(SYS_stat, path, &s) == 0);
    CHECK(syscall(SYS_newfstatat, fd, "", &a, AT_EMPTY_PATH) == 0);
    CHECK(syscall(SYS_statx, fd, "", AT_EMPTY_PATH, STATX_BASIC_STATS, &x) == 0);
    CHECK(S_ISCHR(f.st_mode) && major(f.st_rdev) == maj && minor(f.st_rdev) == min);
    CHECK(S_ISCHR(s.st_mode) && s.st_rdev == f.st_rdev && s.st_size == 0);
    CHECK(a.st_mode == f.st_mode && a.st_rdev == f.st_rdev && a.st_ino == f.st_ino);
    CHECK(x.stx_rdev_major == maj && x.stx_rdev_minor == min && S_ISCHR(x.stx_mode));
    CHECK(f.st_size == 0 && x.stx_ino == f.st_ino);
    if (maj == 136) CHECK(s.st_ino == f.st_ino);
    return 0;
}
int main(void) {
    int master = open("/dev/ptmx", O_RDWR | O_NOCTTY);
    int unlock = 0;
    unsigned n;
    char path[64];
    CHECK(master >= 0);
    CHECK(ioctl(master, TIOCGPTN, &n) == 0);
    CHECK(ioctl(master, TIOCSPTLCK, &unlock) == 0);
    snprintf(path, sizeof path, "/dev/pts/%u", n);
    int slave = open(path, O_RDWR | O_NOCTTY);
    CHECK(slave >= 0);
    CHECK(endpoint(master, "/dev/ptmx", 5, 2) == 0);
    CHECK(endpoint(slave, path, 136, n) == 0);
    CHECK(close(slave) == 0 && close(master) == 0);
    puts("ptmx 5:2 pts 136:index");
    return 0;
}
'''


class TtyStat(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def native(self):
        (self.cwd / 'probe.c').write_text(PROBE)
        binary = self.cwd / 'ttystat'
        self.run_tool('cc', '-O2', '-x', 'c', self.cwd / 'probe.c', '-o', binary)
        native = self.run_tool(binary).stdout
        self.assertEqual(native, b'ptmx 5:2 pts 136:index\n')
        return binary, native

    def test_word_carrier(self):
        def carrier(module):
            return next(line for line in (HERE / module).read_text().splitlines()
                        if line.startswith('def W64 '))
        self.assertEqual(carrier('StatFlow.form'), carrier('Words.form'))

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                       '--elf', '/ttystat', binary, '--', '/ttystat', check=False)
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
            (b'if kind == 20 goto masterPath', b'if kind == 19 goto masterPath',
             b'eq kind (lit 0x14) (ret master)', b'eq kind (lit 0x13) (ret master)'),
            (b'if kind == 21 goto slavePath', b'if kind == 22 goto slavePath',
             b'eq kind (lit 0x15) (read64 entry', b'eq kind (lit 0x16) (read64 entry'),
            (b'p = load64 entry 0x8', b'p = load64 entry 0x10',
             b'read64 entry (lit StatWordEight) (fun (h', b'read64 entry (lit 0x10) (fun (h'),
            (b'p = load64 p 176', b'p = load64 p 168',
             b'read64 h (lit 0xb0)', b'read64 h (lit 0xa8)'),
        ]
        numbers = [
            (b'p = call ptyDev p', b'p = call ptyDev node',
             b'ptyDev symbol (fun', b'ptyDev node (fun'),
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
