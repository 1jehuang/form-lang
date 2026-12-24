"""Write seals apply to kernel transfers, not just write(2)."""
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
#include <stdio.h>
#include <sys/mman.h>
#include <sys/sendfile.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { printf("failure %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define DENIED(e) CHECK((e) == -1 && errno == EPERM)
int main(void) {
    int src = memfd_create("source", MFD_ALLOW_SEALING);
    int dst = memfd_create("target", MFD_ALLOW_SEALING);
    int p[2];
    CHECK(src >= 0 && dst >= 0 && pipe(p) == 0);
    CHECK(write(src, "abcd", 4) == 4 && write(dst, "1234", 4) == 4);
    CHECK(lseek(src, 1, SEEK_SET) == 1 && lseek(dst, 2, SEEK_SET) == 2);
    CHECK(fcntl(dst, F_ADD_SEALS, F_SEAL_WRITE) == 0);
    off_t x = 0, y = 1;
    CHECK(copy_file_range(src, &x, dst, &y, 0, 0) == 0);
    DENIED(copy_file_range(src, &x, dst, &y, 2, 0));
    CHECK(x == 0 && y == 1);
    DENIED(copy_file_range(src, NULL, dst, NULL, 3, 0));
    DENIED(sendfile(dst, src, &x, 1));
    CHECK(x == 0 && lseek(src, 0, SEEK_CUR) == 1);
    CHECK(write(p[1], "xy", 2) == 2 && close(p[1]) == 0);
    DENIED(splice(p[0], NULL, dst, &y, 2, 0));
    CHECK(y == 1 && lseek(dst, 0, SEEK_CUR) == 2);
    char b[6] = {0};
    CHECK(read(p[0], b, 2) == 2 && b[0] == 'x' && b[1] == 'y');
    CHECK(pread(dst, b, 5, 0) == 4);
    puts(b);
    return 0;
}
'''


class SealWrites(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def reference(self):
        binary = self.cwd / 'sealwrites'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), timeout=30, check=True)
        native = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'1234\n'), native.stderr)
        return binary, native.stdout

    def test_native(self):
        self.reference()

    def test_guest(self):
        binary, native = self.reference()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/sealwrites', binary, '--', '/sealwrites'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_mutations(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        cases = [
            ('Pipe', 'pipeMove_sealedTarget', b'rc = call memWrite dst',
             b'rc = call memWrite src', b'memWrite dst (fun', b'memWrite src (fun', 'PipeSealed'),
            ('Storage', 'storageCopy_chunk', b'tmp = call memWrite dst',
             b'tmp = call memWrite src', b'memWrite dst (fun', b'memWrite src (fun', 'StorageSealed'),
            ('Storage', 'storageExtend', b'result = call memWrite node',
             b'result = call memWrite off', b'memWrite node (fun', b'memWrite off (fun',
             'StoragePreservesExtent'),
        ]
        for mod, segment, before, after, plan, forged, law in cases:
            with self.subTest(segment=segment):
                source = self.cwd / (mod + '.form')
                flow = self.cwd / (mod + 'Flow.form')
                code, model = source.read_bytes(), flow.read_bytes()

                def check():
                    return subprocess.run([FORM, '--proof-frame', source.name, frame], cwd=self.cwd,
                                          capture_output=True, timeout=600)

                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                good = frame.read_bytes()
                self.assertEqual(code.count(before), 1)
                self.assertEqual(model.count(plan), 1)
                source.write_bytes(code.replace(before, after))
                for coordinated in (False, True):
                    if coordinated:
                        flow.write_bytes(model.replace(plan, forged))
                    stale = check()
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    tag = b'module ' + mod.encode() + b' '
                    updated, n = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], original)
                    self.assertEqual(n, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    target = law if coordinated else 'ArchFlow_' + segment
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {target} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
                source.write_bytes(code)
                flow.write_bytes(model)
                profile.write_bytes(original)


if __name__ == '__main__':
    unittest.main()
