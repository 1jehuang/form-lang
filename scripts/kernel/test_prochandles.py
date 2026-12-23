"""Proc snapshot handles: native differential and coordinated mutation tests."""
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
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(x,e) do { errno = 0; CHECK((x) == -1 && errno == (e)); } while (0)
int main(void) {
    int fd = open("/proc/self/status", O_RDONLY);
    CHECK(fd >= 0);
    int alias = dup(fd);
    CHECK(alias >= 0);
    struct stat st;
    CHECK(!fstat(alias, &st) && S_ISREG(st.st_mode));
    char buf[8];
    CHECK(read(fd, buf, 2) == 2 && !memcmp(buf, "Na", 2));
    CHECK(pread(alias, buf, 2, 3) == 2 && !memcmp(buf, "e:", 2));
    CHECK(lseek(alias, 0, SEEK_CUR) == 2);
    FAIL(lseek(fd, -3, SEEK_CUR), EINVAL);
    FAIL(lseek(fd, 0, SEEK_END), EINVAL);
    FAIL(fsync(alias), EINVAL);
    FAIL(fdatasync(alias), EINVAL);
    FAIL(ftruncate(alias, 0), EINVAL);
    FAIL(write(fd, "x", 1), EBADF);
    CHECK(!close(fd));
    CHECK(read(alias, buf, 3) == 3 && !memcmp(buf, "me:", 3));
    CHECK(lseek(alias, -4, SEEK_CUR) == 1);
    CHECK(read(alias, buf, 1) == 1 && buf[0] == 'a');
    CHECK(lseek(alias, 0, SEEK_SET) == 0);
    CHECK(read(alias, buf, 5) == 5 && !memcmp(buf, "Name:", 5));
    CHECK(!close(alias));
    for (int i = 0; i < 260; i++) {
        int again = open("/proc/sys/kernel/ostype", O_RDONLY);
        CHECK(again >= 0 && read(again, buf, 5) == 5 && !memcmp(buf, "Linux", 5));
        CHECK(!close(again));
    }
    puts("prochandles");
    return 0;
}
'''

class ProcHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'prochandles'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'prochandles\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/prochandles', binary, '--', '/prochandles'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=180)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_dispatch(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Fd.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=180)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = (
            ('Fd', 'Slot', 'fdDrop', 'HandleCloseChecked',
             '22 goto procRelease', '23 goto procRelease', '0x16) (procClose d', '0x17) (procClose d'),
            ('Fd', 'FileIO', 'fdTransfer', 'ProcRouteChecked',
             'procIO desc buf count writing pos', 'procIO desc buf count writing count',
             'procIO desc buf count writing pos ret', 'procIO desc buf count writing count ret'),
            ('Fd', 'Fd', 'fdCall_lookup', 'ProcCursorChecked',
             '22 goto procSeek', '23 goto procSeek', '0x16) procSeek', '0x17) procSeek'),
        )
        for module, flow, segment, law, before, after, old, new in cases:
            source = self.cwd / (module + '.form')
            plan = self.cwd / (flow + 'Flow.form')
            code, model = source.read_text(), plan.read_text()

            self.assertEqual(code.count(before), 1)
            self.assertEqual(model.count(old), 1)
            source.write_text(code.replace(before, after))
            for coordinated in (False, True):
                with self.subTest(before=before, coordinated=coordinated):
                    if coordinated:
                        plan.write_text(model.replace(old, new))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    tag = b'module ' + module.encode() + b' '
                    updated, n = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], pinned)
                    self.assertEqual(n, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    target = law if coordinated else 'ArchFlow_' + segment
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration {target} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            profile.write_bytes(pinned)
            source.write_text(code)
            plan.write_text(model)


if __name__ == '__main__':
    unittest.main()
