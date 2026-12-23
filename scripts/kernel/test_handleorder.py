"""Native x86-64 current-thread kcmp ABI and proof admission controls."""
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
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#define CHECK(expr) do { if (!(expr)) return __LINE__; } while (0)
#define CMP(x,y,k,a,b) syscall(312,(long)(x),(long)(y),(long)(k),(long)(a),(long)(b))
#define FILECMP(a,b) CMP(t,t,0,a,b)
#define FAIL(expr,code) CHECK((expr) == -1 && errno == (code))
int main(int argc, char **argv) {
    long t = syscall(186);
    CHECK(t > 0);
    int a = open("/dev/null", O_RDONLY), b = open("/dev/null", O_RDONLY);
    int c = dup(a), d = open("/dev/null", O_PATH), e = dup(d);
    CHECK(a >= 0 && b >= 0 && c >= 0 && d >= 0 && e >= 0);
    CHECK(FILECMP(a,a) == 0 && FILECMP(a,c) == 0 && FILECMP(c,a) == 0);
    CHECK(FILECMP(d,e) == 0 && FILECMP(e,d) == 0);
    long r = FILECMP(a,b);
    CHECK((r == 1 || r == 2) && FILECMP(b,a) == 3-r);
    CHECK(FILECMP(c,b) == r && FILECMP(b,c) == 3-r);
    CHECK(CMP(t+(1L<<32),t,1L<<32,a,c) == 0);
    for (int i=1; i<=6; i++) CHECK(CMP(t,t,i,-1,-1) == 0);
    FAIL(CMP(t,t,8,0,0),EINVAL);
    FAIL(CMP(t,t,-1,0,0),EINVAL);
    FAIL(CMP(t,0,0,-1,-1),ESRCH);
    FAIL(CMP(-1,t,1,0,0),ESRCH);
    FAIL(FILECMP(-1,a),EBADF);
    CHECK(close(a) == 0);
    FAIL(FILECMP(c,a),EBADF);
    FAIL(FILECMP(a,a),EBADF);
    CHECK(FILECMP(c,c) == 0);
    if (argc > 1) {
        CHECK(r == 1 && FILECMP(c,b) == 2);
        FAIL(CMP(t,t,7,a,1),EOPNOTSUPP);
    }
    return write(1, "kcmp ok\n", 8) != 8;
}
'''


class Comparison(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'self'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'kcmp ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/self', binary, '--', '/self', 'guest'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'Comparison', 'ComparisonFlow', 'ComparisonLaw', 'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Comparison.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, declaration, pair in (
            ('x != me', 'x != x', 'ComparisonAccess', ('eq (low x) me', 'eq (low x) (low x)')),
            ('y != me', 'y != y', 'ComparisonAccess', ('eq (low y) me', 'eq (low y) (low y)')),
            ('kind >= 8', 'kind >= 9', 'ComparisonAccess', ('(lit 0x8)', '(lit 0x9)')),
            ('kind == 7', 'kind == 6', 'ComparisonAccess', ('(lit 0x7)', '(lit 0x6)')),
            ('b == 0', 'a == 0', 'ComparisonAccess', ('eq b z bad', 'eq a z bad')),
            ('a == b', 'a == a', 'ComparisonAccess', ('eq a b', 'eq a a')),
            ('p == a', 'p == b', 'ComparisonFirst', ('eq p a', 'eq p b')),
            ('i >= 256', 'i >= 257', 'ComparisonFirst', ('(lit 0x100)', '(lit 0x101)')),
            ('i = i + 1', 'i = i + 2', 'ComparisonFirst', ('plus i (lit 0x1)', 'plus i (lit 0x2)')),
            ('Frame_r10', 'Frame_r8', 'ArchFlow_compareCall', None),
            ('return 2', 'return 1', 'ArchFlow_compareCall_scan', None),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                source = (HERE / 'Comparison.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.cwd / 'Comparison.form').write_text(source.replace(before, after))
                plan = (HERE / 'ComparisonFlow.form').read_text()
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                    plan = plan.replace(*pair)
                (self.cwd / 'ComparisonFlow.form').write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Comparison [0-9a-f]{64}$',
                                         b'module Comparison ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
