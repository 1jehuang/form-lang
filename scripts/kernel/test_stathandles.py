"""Native and guest O_PATH authority checks and repinned mutations."""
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
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define FAIL(x,e) CHECK((x) == -1 && errno == (e))
int main(void) {
    char buf[512], name[64];
    struct stat st, other;
    struct statx sx;
    int w = open("item", O_WRONLY|O_CREAT|O_EXCL, 0600);
    CHECK(w >= 0 && write(w, "abc", 3) == 3 && close(w) == 0);
    CHECK(symlink("item", "alias") == 0);
    for (int link = 0; link <= 1; ++link) {
        int fd = open(link ? "alias" : "item", O_PATH|(link ? O_NOFOLLOW : 0));
        CHECK(fd >= 0 && !syscall(SYS_fstat, fd, &st));
        CHECK(link ? S_ISLNK(st.st_mode) : S_ISREG(st.st_mode));
        CHECK(st.st_size == (link ? 4 : 3));
        CHECK(!syscall(SYS_newfstatat, fd, "", &other, AT_EMPTY_PATH));
        CHECK(st.st_ino == other.st_ino && st.st_mode == other.st_mode);
        CHECK(!syscall(SYS_statx, fd, "", AT_EMPTY_PATH, STATX_BASIC_STATS, &sx));
        CHECK(st.st_ino == sx.stx_ino && st.st_mode == sx.stx_mode && st.st_size == sx.stx_size);
        FAIL(syscall(SYS_newfstatat, fd, "", &other, 0), ENOENT);
        snprintf(name, sizeof(name), "/proc/self/fd/%d", fd);
        CHECK(!syscall(SYS_lstat, name, &other) && other.st_mode == S_IFLNK);
        CHECK(!syscall(SYS_stat, name, &other) && other.st_ino == st.st_ino);
        if (link) {
            memset(buf, '!', 8);
            CHECK(readlinkat(fd, "", buf, 2) == 2 && !memcmp(buf, "it!", 3));
            CHECK(readlinkat(fd, "", buf, 8) == 4 && !memcmp(buf, "item!", 5));
            FAIL(syscall(SYS_readlinkat, fd, "", 1, 4), EFAULT);
        } else {
            FAIL(readlinkat(fd, "", buf, 8), ENOENT);
        }
        CHECK(!syscall(SYS_faccessat2, fd, "", F_OK, AT_EMPTY_PATH));
        FAIL(syscall(SYS_faccessat2, fd, "", F_OK, 0), ENOENT);
        FAIL(syscall(SYS_faccessat2, fd, "", 8, AT_EMPTY_PATH), EINVAL);
        if (!link) {
            CHECK(!syscall(SYS_faccessat2, fd, "", R_OK, AT_EMPTY_PATH|AT_EACCESS));
            FAIL(syscall(SYS_faccessat2, fd, "", X_OK, AT_EMPTY_PATH), EACCES);
            CHECK(!chmod("item", 0700));
            CHECK(!syscall(SYS_faccessat2, fd, "", X_OK, AT_EMPTY_PATH));
        }
        FAIL(syscall(SYS_fchown, fd, -1, -1), EBADF);
        FAIL(syscall(SYS_utimensat, fd, NULL, NULL, 0), EBADF);
        FAIL(read(fd, buf, 1), EBADF);
        CHECK(!close(fd));
        FAIL(syscall(SYS_fstat, fd, &st), EBADF);
        FAIL(syscall(SYS_faccessat2, fd, "", F_OK, AT_EMPTY_PATH), EBADF);
        FAIL(readlinkat(fd, "", buf, 8), EBADF);
    }
    int dir = open(".", O_PATH|O_DIRECTORY);
    CHECK(dir >= 0 && !syscall(SYS_fstat, dir, &st) && S_ISDIR(st.st_mode));
    FAIL(syscall(SYS_getdents64, dir, buf, sizeof(buf)), EBADF);
    CHECK(!close(dir));
    puts("stat handles ok");
}
'''


class StatHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def native(self):
        binary = self.root / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, cwd=self.root, timeout=30)
        native = subprocess.check_output([binary], cwd=self.root, timeout=30)
        self.assertEqual(native, b'stat handles ok\n')
        return binary, native

    def test_linux_reference(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        result = subprocess.run([KERNEL, '--tcg', '--report', '--memory', '256',
                                 '--elf', '/probe', binary, '--', '/probe'],
                                cwd=self.root, capture_output=True, timeout=45)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n' + native + b'\nForm Kernel: exit 0x0 \n'),
                         result.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.root / source.name)
        profile = self.root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Stat.form', frame],
                                  cwd=self.root, capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        for segment, before, after in (
            ('statSelect', 'if nr == 5 goto raw', 'if nr == 93 goto raw'),
            ('statCall_scan', 'mode != 0xa000 goto missing', 'mode != 0x8000 goto missing'),
            ('statCall_supported', 'if i == 257 goto current', 'if i == 258 goto current'),
            ('statCall_namedReady', 'ok = tmp & 0x200000', 'ok = tmp & 0x100000'),
            ('both', 'if nr == 5 goto raw', 'if nr == 93 goto raw'),
            ('access', 'if nr == 439 goto raw', 'if nr == 280 goto raw'),
        ):
            with self.subTest(segment=segment):
                profile.write_bytes(pinned)
                source = (HERE / 'Stat.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.root / 'Stat.form').write_text(source.replace(before, after))
                plan = (HERE / 'StatFlow.form').read_text()
                declaration = 'ArchFlow_' + segment
                if segment == 'access':
                    self.assertEqual(plan.count('eq nr (lit StatWordFaccessat2) raw'), 1)
                    plan = plan.replace('eq nr (lit StatWordFaccessat2) raw', 'eq nr (lit 0x118) raw')
                    declaration = 'StatSelectChecked'
                if segment == 'both':
                    self.assertEqual(plan.count('eq nr (lit StatWordFive) raw'), 1)
                    plan = plan.replace('eq nr (lit StatWordFive) raw', 'eq nr (lit 0x5d) raw')
                    declaration = 'StatSelectChecked'
                (self.root / 'StatFlow.form').write_text(plan)
                stale = check()
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)
