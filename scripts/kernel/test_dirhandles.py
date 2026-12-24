"""O_PATH directory descriptors and repinned guard regressions."""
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
#define CHECK(expr) do { if (!(expr)) return __LINE__; } while (0)
#define FAILS(expr, code) CHECK((expr) == -1 && errno == (code))
int main(void) {
    CHECK(mkdir("base", 0700) == 0);
    int d = open("base", O_PATH | O_DIRECTORY);
    CHECK(d >= 0 && mkdirat(d, "sub", 0700) == 0);
    int w = openat(d, "sub/item", O_WRONLY | O_CREAT | O_EXCL, 0600);
    CHECK(w >= 0 && write(w, "x", 1) == 1 && close(w) == 0);
    int f = openat(d, "sub/item", O_PATH);
    CHECK(f >= 0);
    FAILS(fchdir(f), ENOTDIR);
    FAILS(openat(f, "child", O_RDONLY), ENOTDIR);
    CHECK(symlink("base", "link") == 0);
    int l = open("link", O_PATH | O_NOFOLLOW);
    CHECK(l >= 0);
    FAILS(fchdir(l), ENOTDIR);
    FAILS(openat(l, "sub", O_RDONLY), ENOTDIR);
    CHECK(close(l) == 0 && fchdir(d) == 0);
    char c;
    int r = open("sub/item", O_RDONLY);
    CHECK(r >= 0 && read(r, &c, 1) == 1 && c == 'x' && close(r) == 0);
    CHECK(unlinkat(d, "sub/item", 0) == 0);
    FAILS(fchdir(f), ENOTDIR);
    CHECK(close(f) == 0 && close(d) == 0);
    FAILS(fchdir(d), EBADF);
    FAILS(openat(d, "sub", O_RDONLY), EBADF);
    puts("directory handles ok");
    return 0;
}
'''


class DirHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'dirhandles'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(output, b'directory handles ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/dirhandles', binary, '--', '/dirhandles'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_guards(self):
        for file in HERE.glob('*.form'):
            shutil.copyfile(file, self.cwd / file.name)
        source = self.cwd / 'Names.form'
        proof = self.cwd / 'DirHandlesLaw.form'
        profile = self.cwd / 'Architecture.form'
        frame = self.cwd / 'frame'
        code, law, original = (file.read_bytes() for file in (source, proof, profile))

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Names.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        # Change each consumer alone, then both with the exact CPS guard.
        # Only the independent law should catch the coordinated mutation.
        for segments, expected in [(['nsResolve'], 'ArchFlow_nsResolve'),
                                   (['fsMeta'], 'ArchFlow_fsMeta'),
                                   (['nsResolve', 'fsMeta'], 'DirHandleDataChecked')]:
            with self.subTest(segments=segments):
                changed = code
                for segment in segments:
                    start = b'proc nsResolve ' if segment == 'nsResolve' else b'setcwd:'
                    prefix, marker, rest = changed.partition(start)
                    self.assertTrue(marker)
                    changed = prefix + marker + rest.replace(b'if data != 0 goto bad',
                                                              b'if data == 0 goto bad', 1)
                source.write_bytes(changed)
                proof.write_bytes(law if len(segments) == 1 else law.replace(
                    b'eq data (lit 0x0) pass other', b'eq data (lit 0x0) other pass', 1))
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Names [0-9a-f]{64}$',
                                         b'module Names ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {expected} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
