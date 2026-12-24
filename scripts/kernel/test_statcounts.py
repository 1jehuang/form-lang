"""Link count admission checks and a native/guest Linux ABI regression."""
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
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) exit(__LINE__); } while (0)
static unsigned long ino;
static void counts(int fd, const char *path) {
    struct stat s;
    struct statx x;
    CHECK((path ? syscall(SYS_stat, path, &s) : syscall(SYS_fstat, fd, &s)) == 0);
    CHECK(syscall(SYS_statx, path ? AT_FDCWD : fd, path ? path : "",
                  path ? 0 : AT_EMPTY_PATH, STATX_BASIC_STATS, &x) == 0);
    if (!ino) ino = s.st_ino;
    CHECK(S_ISREG(s.st_mode) && s.st_ino == ino && x.stx_ino == ino);
    CHECK(!s.st_rdev && !x.stx_rdev_major && !x.stx_rdev_minor);
    CHECK((x.stx_mask & STATX_NLINK) && s.st_nlink == x.stx_nlink);
    printf("%lu\n", s.st_nlink);
}
int main(void) {
    int fd = open("origin", O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(fd >= 0);
    counts(fd, NULL);
    CHECK(link("origin", "alias") == 0);
    counts(fd, "origin");
    counts(fd, "alias");
    CHECK(link("origin", "second") == 0);
    counts(fd, NULL);
    CHECK(unlink("origin") == 0);
    counts(fd, "alias");
    CHECK(unlink("second") == 0);
    counts(fd, NULL);
    CHECK(unlink("alias") == 0);
    counts(fd, NULL);
    CHECK(close(fd) == 0);
    ino = 0;
    fd = syscall(SYS_memfd_create, "anonymous", 0);
    CHECK(fd >= 0);
    counts(fd, NULL);
    CHECK(close(fd) == 0);
}
'''


class StatCounts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def native(self):
        (self.cwd / 'probe.c').write_text(PROBE)
        binary = self.cwd / 'counts'
        self.run_tool('cc', '-O2', '-x', 'c', self.cwd / 'probe.c', '-o', binary)
        native = self.run_tool(binary).stdout
        self.assertEqual(native, b'1\n2\n2\n3\n2\n1\n0\n0\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                       '--elf', '/counts', binary, '--', '/counts', check=False)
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
        # Each pair changes both the procedure and its exact CPS flow. After
        # repinning, the independent law (not the digest or flow) must reject it.
        cases = [
            (b'if kind != 0x8000 goto layout', b'if kind != 0x2000 goto layout',
             b'eq kind (lit 0x8000)', b'eq kind (lit 0x2000)'),
            (b'if rdev == 0 goto layout', b'if rdev == 1 goto layout',
             b'eq rdev z fallback', b'eq rdev one fallback'),
            (b'if kind == 0 goto layout', b'if kind == 1 goto layout',
             b'eq meta z (layout', b'eq meta one (layout'),
            (b'ok = load64 kind 56', b'ok = load64 kind 48',
             b'read64 meta (lit 0x38)', b'read64 meta (lit 0x30)'),
            (b'links = links + ok', b'links = links + 1',
             b'plus base n', b'plus base one'),
            (b'links = 0', b'links = 1', b'(aliases z)', b'(aliases one)'),
            (b'if kind == 0xa000 goto counted', b'if kind == 0x8000 goto counted',
             b'eq kind (lit 0xa000) counted', b'eq kind (lit 0x8000) counted'),
            (b'if kind == 0xa000 goto counted', b'if kind == 0x2000 goto counted',
             b'eq kind (lit 0xa000) counted', b'eq kind (lit 0x2000) counted'),
            (b'rdev = 0\nok = load64 kind', b'rdev = kind\nok = load64 kind',
             b'layout z ', b'layout rdev '),
        ]
        vnode = [
            (b'if tmp == 0xa000 goto countedDev', b'if tmp == 0x8000 goto countedDev',
             b'eq kind (lit 0xa000) (finish node)', b'eq kind (lit 0x8000) (finish node)'),
            (b'if tmp == 0xa000 goto countedDev', b'if tmp == 0x2000 goto countedDev',
             b'eq kind (lit 0xa000) (finish node)', b'eq kind (lit 0x2000) (finish node)'),
            (b'rdev = node', b'rdev = ino', b'(finish node)', b'(finish ino)'),
        ]
        records = [
            (b'store64 dst links 16', b'store64 dst 1 16',
             b'q (lit 0x10) links', b'q (lit 0x10) one'),
            (b'store32 dst links 16', b'store32 dst 1 16',
             b'w (lit 0x10) links', b'w (lit 0x10) one'),
        ]
        for before, after, old, new in cases + vnode + records:
            mutation = before, after, old, new
            if mutation in vnode:
                flow, guard = 'StatFlow.form', b'StatVnode'
            else:
                flow = 'DentsFlow.form'
                guard = b'StatRecords' if mutation in records else b'StatCounts'
            with self.subTest(mutation=after):
                marker = b'def ' + guard + b' : Prop :='
                plan, law = (HERE / flow).read_bytes().split(marker)
                # Both counted kinds share the pointer, both count exits clear it.
                self.assertEqual(plan.count(old), 2 if old in (b'(finish node)', b'layout z ') else 1)
                (self.cwd / flow).write_bytes(plan.replace(old, new) + marker + law)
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
                                 b'declaration ' + guard + b'Checked failed type checking\n')
                shutil.copyfile(HERE / flow, self.cwd / flow)
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
