"""Residency and sync comparisons after the normal kernel build."""
import re
import shutil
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
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

enum { P = 4096 };
static unsigned char v[4098];
static long run(int nr, void *a, size_t n, unsigned long x) {
    errno = 0;
    long rc = syscall(nr, a, n, x);
    return rc ? -errno : 0;
}
#define CORE(a,n,b) run(SYS_mincore,a,n,(unsigned long)(b))
#define SYNC(a,n,f) run(SYS_msync,a,n,f)
static void show(void *p, size_t len) {
    for (int i = 0; i < 4; ++i) v[i] = 9;
    long rc = CORE(p, len, v);
    printf("%ld %d%d%d%d\n", rc, v[0], v[1], v[2], v[3]);
}
int main(void) {
    unsigned char *p = mmap(NULL, 4*P, 3, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 1;
    show(p, 2*P+1);
    p[P] = 7;
    show(p, 3*P);
    if (mprotect(p+P, P, PROT_NONE)) return 2;
    show(p, 3*P);
    printf("%ld %ld %ld %ld %ld\n", CORE(p+1, 1, v), CORE(p, 1, 1),
           CORE(p, 1, p+P), CORE(p, 0, 0), CORE(p, (size_t)-1, v));
    for (int i = 0; i < 9; i++) printf("%ld ", SYNC(p, 2*P+1, i));
    printf("%ld %ld %ld\n", SYNC(p+1, 0, 4), SYNC(p, 0, 4), SYNC(p, -1, 4));
    if (mprotect(p+P, P, 3) || madvise(p+P, P, MADV_DONTNEED)) return 3;
    show(p, 3*P);
    if (CORE(p, 3*P, p)) return 4;
    printf("%d%d%d\n", p[0], p[1], p[2]);
    show(p, 3*P);
    if (munmap(p+P, P)) return 5;
    show(p, 3*P);
    printf("%ld %ld\n", SYNC(p, 3*P, 4), SYNC(p+P, 1, 1));
    unsigned char *big = mmap(NULL, 4097*P, 3, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (big == MAP_FAILED) return 6;
    /* Leave large reservation untouched to avoid transparent huge pages. */
    v[4095] = v[4096] = v[4097] = 9;
    if (CORE(big, 4096*P+1, v)) return 7;
    printf("%d%d%d\n", v[4095], v[4096], v[4097]);
    int fd = open("res-file", O_CREAT|O_TRUNC|O_RDWR, 0600);
    if (fd < 0 || write(fd, v, P) != P) return 8;
    unsigned char *file = mmap(NULL, P, 3, MAP_SHARED, fd, 0);
    if (file == MAP_FAILED) return 9;
    file[0] = 42;
    if (SYNC(file, 1, MS_SYNC)) return 10;
    show(file, P);
    if (lseek(fd, 0, SEEK_SET) || read(fd, v, 1) != 1 || v[0] != 42) return 11;
    return 0;
}
'''
HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class Residency(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def reference(self):
        binary = self.cwd / 'residency'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        return binary, native

    def test_native(self):
        self.assertEqual(self.reference()[1], b"""0 0009
0 0109
0 0109
-22 -14 -14 0 -12
0 0 0 0 0 -22 0 -22 -22 -22 0 0
0 0009
000
0 1009
-12 1999
-12 -12
009
0 1999
""")

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        frame = self.cwd / 'frame'
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()

        def check():
            return subprocess.run([FORM, '--proof-frame', 'GuestResidency.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, code, bad, plan, replacement in (
            ('ArchFlow_residencyRead_scan', 'store8 dst 1', 'store8 dst 0', None, None),
            ('ResLeafGuard', 'pgWalk va 0', 'pgWalk va 1', 'walk va z', 'walk va (lit 0x1)'),
            ('ResLeafGuard', 'bits & 4', 'bits & 2', 'band bits (lit 0x4)', 'band bits (lit 0x2)'),
            ('ResReadGuard', 'store8 dst 1', 'store8 dst 0', '(emit one)', '(emit z)'),
            ('ResReadGuard', 'userOk vec n 1', 'userOk vec n 0', 'user vec count one', 'user vec count z'),
            ('ResReadGuard', 'if n < 4096', 'if n < 4097', 'lt size page', 'lt size (lit 0x1001)'),
            ('ResSyncGuard', 'flush = flags & 4', 'flush = flags & 1',
             'step missing (band flags (lit 0x4))', 'step missing (band flags (lit 0x1))'),
            ('ResCallGuard', 'if arg > 7', 'if arg > 8', 'lt (lit 0x7) flags', 'lt (lit 0x8) flags'),
            ('ResCallGuard', 'if a < 0x400000', 'if a < 0x200000',
             'lt a (lit 0x400000)', 'lt a (lit 0x200000)'),
        ):
            with self.subTest(change=code):
                profile.write_bytes(original)
                for name, old, new in [('GuestResidency', code, bad), ('ResidencyFlow', plan, replacement)]:
                    filename = name + '.form'
                    text = (HERE / filename).read_text()
                    if old:
                        self.assertIn(old, text)
                        text = text.replace(old, new)
                    (self.cwd / filename).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([a-f0-9]{64})',
                                      stale.stderr.strip())
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module GuestResidency [0-9a-f]{64}$',
                                         b'module GuestResidency ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr.strip(),
                                 b'declaration ' + declaration.encode() + b' failed type checking')
                self.assertEqual(frame.read_bytes(), good)

    def test_guest(self):
        binary, native = self.reference()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/residency', binary, '--', '/residency'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
