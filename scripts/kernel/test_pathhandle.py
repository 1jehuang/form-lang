"""O_PATH Linux comparison and paired repinned guard regressions."""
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
#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)
#define ERROR(e, code) CHECK((e) == -1 && errno == (code))
int main(void) {
    char ch = 'x';
    struct stat st;
    CHECK(mkdir("ph", 0700) == 0);
    int dir = open("ph", O_PATH|O_DIRECTORY|O_CLOEXEC);
    CHECK(dir >= 0 && fcntl(dir, F_GETFL) == (O_PATH|O_DIRECTORY));
    ERROR(openat(dir, "obj", O_PATH|O_CREAT, 0600), ENOENT);
    int file = openat(dir, "obj", O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(file >= 0 && write(file, &ch, 1) == 1 && close(file) == 0);
    int path = openat(dir, "obj", O_PATH|O_CLOEXEC|O_RDWR|O_TRUNC|O_APPEND);
    CHECK(path >= 0 && fcntl(path, F_GETFL) == O_PATH);
    CHECK(fcntl(path, F_GETFD) == FD_CLOEXEC && fcntl(path, F_SETFD, 0) == 0);
    CHECK(!fcntl(path, F_GETFD) && !fstat(path, &st) && st.st_size == 1);
    ERROR(read(path, &ch, 1), EBADF);
    ERROR(write(path, &ch, 1), EBADF);
    ERROR(lseek(path, 0, SEEK_SET), EBADF);
    ERROR(fchmod(path, 0644), EBADF);
    ERROR(ftruncate(path, 0), EBADF);
    ERROR(fcntl(path, F_SETFL, O_APPEND), EBADF);
    ERROR(openat(dir, "obj", O_PATH|O_DIRECTORY), ENOTDIR);
    int copy = dup(path);
    CHECK(copy >= 0 && copy != path && fcntl(copy, F_GETFL) == O_PATH);
    CHECK(dup2(path, copy) == copy && dup3(path, copy, O_CLOEXEC) == copy);
    CHECK(fcntl(copy, F_GETFD) == FD_CLOEXEC && !close(copy));
    copy = fcntl(path, F_DUPFD_CLOEXEC, 20);
    CHECK(copy >= 20 && fcntl(copy, F_GETFD) == FD_CLOEXEC && !close(path));
    ERROR(read(copy, &ch, 1), EBADF);
    CHECK(!close(copy) && !symlink("obj", "ph/link"));
    unsigned long h[3] = {O_PATH|O_CREAT, 0, 0};
    ERROR(syscall(437, dir, "obj", h, sizeof h), EINVAL);
    h[0] = O_PATH|O_RDWR;
    ERROR(syscall(437, dir, "obj", h, sizeof h), EINVAL);
    h[0] = O_PATH|O_NOFOLLOW|O_CLOEXEC;
    path = syscall(437, dir, "link", h, sizeof h);
    CHECK(path >= 0 && fcntl(path, F_GETFL) == (O_PATH|O_NOFOLLOW));
    CHECK(!fstat(path, &st) && S_ISLNK(st.st_mode) && !close(path));
    h[2] = 4 | 8;
    path = syscall(437, dir, "link", h, sizeof h);
    CHECK(path >= 0 && !fstat(path, &st) && S_ISLNK(st.st_mode) && !close(path));
    path = openat(dir, "link", O_PATH);
    CHECK(path >= 0 && !fstat(path, &st) && S_ISREG(st.st_mode));
    CHECK(!close(path) && !close(dir));
    path = open("/dev/null", O_PATH);
    CHECK(path >= 0 && !fstat(path, &st) && S_ISCHR(st.st_mode));
    ERROR(write(path, &ch, 1), EBADF);
    CHECK(!close(path));
    puts("path handles ok");
    return 0;
}
'''


class PathHandle(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check,
                              timeout=180 if '--proof-frame' in args else 45)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(output, b'path handles ok\n')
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
        source = self.cwd / 'Fd.form'
        code = source.read_bytes()

        def check():
            return self.run_tool(FORM, '--proof-frame', 'Fd.form', frame, check=False)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, before, after, module, old, new in (
            ('fdEntry', 'num = num & 0x200000', 'num = num & 0x400000',
             'SlotFlow', 'eq (band flags (lit 0x200000)) z (ret d)', 'eq (band flags (lit 0x400000)) z (ret d)'),
            ('fdCall_selectHandle', 'if op == 32 goto rawLookup', 'if op == 1 goto rawLookup',
             'FdFlow', 'eq op (lit 0x20) raw', 'eq op (lit 0x1) raw'),
            ('fdCall_selectHandle', 'if tmp == 3 goto rawLookup', 'if tmp == 4 goto rawLookup',
             'FdFlow', 'eq cmd (lit 0x3) raw', 'eq cmd (lit 0x4) raw'),
        ):
            plan = self.cwd / (module + '.form')
            flow = plan.read_text()
            self.assertEqual(flow.count(old), 1)
            self.assertEqual(code.count(before.encode()), 1)
            source.write_bytes(code.replace(before.encode(), after.encode()))
            for paired in (False, True):
                with self.subTest(segment=segment, paired=paired):
                    plan.write_text(flow.replace(old, new) if paired else flow)
                    failed = 'PathFilterChecked' if paired else 'ArchFlow_' + segment
                    profile.write_bytes(original)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Fd [0-9a-f]{64}$',
                                             b'module Fd ' + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {failed} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            plan.write_text(flow)


if __name__ == '__main__':
    unittest.main()
