"""Regular node creation Linux x86-64 regressions."""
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
    struct stat st;
    umask(0027);
    CHECK(!syscall(SYS_mknod, "plain", 0777, 123));
    CHECK(!stat("plain", &st) && st.st_mode == (S_IFREG|0750) && !st.st_size);
    int f = open("plain", O_RDWR);
    CHECK(f >= 0 && write(f, "x", 1) == 1);
    ERR(syscall(SYS_mknod, "plain", S_IFREG, 0), EEXIST);
    CHECK(!fstat(f, &st) && st.st_size == 1 && st.st_mode == (S_IFREG|0750));
    ERR(syscall(SYS_mknodat, f, "bad", 0600, 0), ENOTDIR);
    CHECK(!close(f));
    CHECK(!mkdir("dir", 0700));
    int d = open("dir", O_DIRECTORY|O_RDONLY);
    CHECK(d >= 0);
    CHECK(!syscall(SYS_mknodat, d, "child", S_IFREG|0666, 0));
    CHECK(!stat("dir/child", &st) && st.st_mode == (S_IFREG|0640));
    ERR(syscall(SYS_mknodat, d, "child", 0600, 0), EEXIST);
    CHECK(!close(d));
    ERR(syscall(SYS_mknodat, -1, "bad", 0600, 0), EBADF);
    ERR(syscall(SYS_mknod, (void *)1, 0600, 0), EFAULT);
    ERR(syscall(SYS_mknod, "missing/file", 0600, 0), ENOENT);
    ERR(syscall(SYS_mknod, "bad/", 0600, 0), ENOENT);
    ERR(syscall(SYS_mknod, "bad", S_IFCHR|0600, 0x103), EPERM);
    ERR(syscall(SYS_mknodat, AT_FDCWD, "bad", S_IFBLK, 0x801), EPERM);
    ERR(syscall(SYS_mknod, "bad", S_IFDIR, 0), EPERM);
    ERR(syscall(SYS_mknod, "bad", S_IFLNK, 0), EINVAL);
    ERR(stat("bad", &st), ENOENT);
    puts("nodes ok");
    return 0;
}
'''


class DeviceNodes(unittest.TestCase):
    def native(self):
        if os.geteuid() == 0:
            self.skipTest('requires unprivileged Linux user')
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'nodes'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=tmp.name,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'nodes ok\n'))
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, expected = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/nodes', binary, '--', '/nodes'],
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
            return subprocess.run([FORM, '--proof-frame', 'Names.form', frame], cwd=root,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for decl, before, after, flow, old, new in (
            ('ArchFlow_fsMeta', 'if nr == 259 goto resolve', 'if nr == 260 goto resolve', None, None, None),
            ('ArchFlow_fsMeta_resolve', 'if nr == 133 goto nod', 'if nr == 134 goto nod', None, None, None),
            ('ArchFlow_fsMeta_nod', 'if flags == 0x2000 goto bad', 'if flags == 0x2000 goto regular', None, None, None),
            ('NodAdmissionChecked', 'if flags == 0x8000 goto regular', 'if flags == 0x2000 goto regular',
             'NamesFlow', 'eq typ (lit 0x8000) regular', 'eq typ (lit 0x2000) regular'),
            ('NodAdmissionChecked', 'nod:\nerr = 17\nif v != 0 goto bad', 'nod:\nerr = 17\nif v != 1 goto bad',
             'NamesFlow', 'eq node z (eq typ z regular', 'eq node (lit 0x1) (eq typ z regular'),
        ):
            with self.subTest(change=before):
                profile.write_bytes(pinned)
                for module in ('Names', 'NamesFlow'):
                    src = HERE / (module + '.form')
                    text = src.read_text()
                    if module == 'Names' or module == flow:
                        a, b = (before, after) if module == 'Names' else (old, new)
                        self.assertEqual(text.count(a), 1)
                        text = text.replace(a, b)
                    (root / src.name).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Names [0-9a-f]{64}$',
                                         b'module Names ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
