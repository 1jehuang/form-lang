"""Legacy directory and unprivileged ownership Linux x86-64 regressions."""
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
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
int main(void) {
    CHECK(mkdir("box", 0700) == 0);
    int d = open("box", O_DIRECTORY | O_RDONLY);
    CHECK(d >= 0);
    int f = open("box/abcd", O_CREAT | O_RDWR, 0600);
    CHECK(f >= 0);
    CHECK(symlink("missing", "box/s") == 0);
    unsigned u = getuid(), g = getgid();
    CHECK(syscall(SYS_chown, "box/abcd", u, g) == 0);
    CHECK(syscall(SYS_fchown, f, -1, 0x100000000UL + g) == 0);
    CHECK(syscall(SYS_lchown, "box/s", u, -1) == 0);
    CHECK(syscall(SYS_fchownat, d, "s", -1, g, AT_SYMLINK_NOFOLLOW) == 0);
    CHECK(syscall(SYS_fchownat, f, "", u, g, AT_EMPTY_PATH) == 0);
    ERR(syscall(SYS_fchownat, f, (void *)0, u, g, AT_EMPTY_PATH), EFAULT);
    ERR(syscall(SYS_fchownat, f, "", u, g, 0), ENOENT);
    ERR(syscall(SYS_fchownat, d, "abcd", u, g, 1), EINVAL);
    ERR(syscall(SYS_fchownat, d, "abcd", -1, 0xfffffffeU, 0), EPERM);
    ERR(syscall(SYS_chown, "box/s", 0, -1), ENOENT);
    ERR(syscall(SYS_chown, "box/abcd", 0, -1), EPERM);
    ERR(syscall(SYS_fchown, -1, u, g), EBADF);
    ERR(syscall(SYS_lchown, (void *)1, u, g), EFAULT);
    struct stat st;
    CHECK(fstat(f, &st) == 0 && st.st_uid == u && st.st_gid == g);
    unsigned char buf[25];
    ERR(syscall(SYS_getdents, -1, buf, 24), EBADF);
    ERR(syscall(SYS_getdents, f, buf, 24), ENOTDIR);
    ERR(syscall(SYS_getdents, d, buf, 23), EINVAL);
    ERR(syscall(SYS_getdents, d, (void *)1, 24), EFAULT);
    CHECK(close(d) == 0);
    d = open("box", O_DIRECTORY | O_RDONLY);
    CHECK(d >= 0);
    unsigned seen = 0;
    for (int i = 0; i < 4; i++) {
        memset(buf, 0xaa, sizeof buf);
        CHECK(syscall(SYS_getdents, d, buf, 24) == 24);
        CHECK(buf[16] == 24 && !buf[17] && buf[24] == 0xaa);
        char *name = (char *)buf + 18;
        CHECK(memchr(name, 0, 5));
        if (!strcmp(name, ".") && buf[23] == 4) seen |= 1;
        if (!strcmp(name, "..") && buf[23] == 4) seen |= 2;
        if (!strcmp(name, "abcd") && buf[23] == 8) seen |= 4;
        if (!strcmp(name, "s") && buf[23] == 10) seen |= 8;
    }
    CHECK(seen == 15 && syscall(SYS_getdents64, d, buf, 24) == 0);
    puts("legacy metadata ok");
    return 0;
}
'''


class LegacyMeta(unittest.TestCase):
    def native(self):
        if os.geteuid() == 0:
            self.skipTest('requires unprivileged Linux user')
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'legacy'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=tmp.name,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'legacy metadata ok\n'))
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, expected = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/legacy', binary, '--', '/legacy'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + expected +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        for src in HERE.glob('*.form'):
            shutil.copyfile(src, root / src.name)
        profile = root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Stat.form', frame], cwd=root,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for decl, before, after, flow, old, new in (
            ('ArchFlow_statCall', 'flags = load64 frame Frame_r8', 'flags = load64 frame Frame_r9',
             None, None, None),
            ('ArchFlow_statCall_finish', 'volumeOwner node dst accessMode',
             'volumeOwner node accessMode dst', None, None, None),
            ('ArchFlow_statCall_owner', 'tmp = mode & 0xc00', 'tmp = mode & 0x400', None, None, None),
            ('ArchFlow_statDents_emit', 'p = size - 1', 'p = size - 2', None, None, None),
            ('MetaOwnershipChecked', 'tmp = accessMode & 0xffffffff', 'tmp = dst & 0xffffffff',
             'StatFlow', 'accept dst (accept access', 'accept dst (accept dst'),
            ('MetaLegacyChecked', 'dst = dst + 18', 'dst = dst + 19',
             'DentsFlow', 'payload (lit 0x12)', 'payload (lit 0x13)'),
            ('MetaLegacyChecked', 'userOk dst size 1', 'userOk dst size 0',
             'DentsFlow', '(writable dst size one', '(writable dst size z'),
        ):
            with self.subTest(change=before):
                profile.write_bytes(pinned)
                for module in ('Stat', 'DentsFlow', 'StatFlow'):
                    src = HERE / (module + '.form')
                    text = src.read_text()
                    if module == 'Stat' or module == flow:
                        a, b = (before, after) if module == 'Stat' else (old, new)
                        self.assertEqual(text.count(a), 1)
                        text = text.replace(a, b)
                    (root / src.name).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
