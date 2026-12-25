"""Unix98 PTY namespace and publication protocol regressions."""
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
#include <sys/sysmacros.h>
#include <sys/ioctl.h>
#include <stdlib.h>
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
    char path[64];
    const char *masters[] = {"/dev/ptmx", "/dev/pts/ptmx"};
    for (int i = 0; i < 2; ++i) {
        CHECK(fstatat(AT_FDCWD, masters[i], &st, 0) == 0);
        CHECK(S_ISCHR(st.st_mode) && st.st_rdev == makedev(5, 2));
        // Native devpts may use ptmxmode=0000. Exercise reuse either way.
        int m = i && (st.st_mode & 0666) == 0666 ? open(masters[i], O_RDWR|O_NOCTTY)
                                                 : posix_openpt(O_RDWR|O_NOCTTY);
        CHECK(m >= 0);
        unsigned index;
        CHECK(ioctl(m, TIOCGPTN, &index) == 0);
        CHECK(ptsname_r(m, path, sizeof path) == 0);
        CHECK(fstatat(AT_FDCWD, path, &st, 0) == 0);
        CHECK(S_ISCHR(st.st_mode) && st.st_rdev == makedev(136, index));
        CHECK(grantpt(m) == 0);
        ERR(open(path, O_RDWR|O_NOCTTY), EIO);
        CHECK(unlockpt(m) == 0);
        int s = open(path, O_RDWR|O_NOCTTY);
        CHECK(s >= 0);
        int alias = dup(m);
        CHECK(alias >= 0 && close(m) == 0);
        CHECK(fstatat(AT_FDCWD, path, &st, 0) == 0);
        CHECK(close(alias) == 0);
        ERR(fstatat(AT_FDCWD, path, &st, 0), ENOENT);
        CHECK(close(s) == 0);
    }
    puts("nodes ok");
    return 0;
}
'''


class TtyNodes(unittest.TestCase):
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
            return subprocess.run([FORM, '--proof-frame', 'TtyNodes.form', frame], cwd=root,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for decl, before, after, flow, old, new in (
            ('SysBoot', 'v = load64 v 72', 'v = load64 v 80', 'TtyNodesFlow',
             'read64 arena (lit 0x48)', 'read64 arena (lit 0x50)'),
            ('ArchFlow_ptyNodes_loop', 'i >= 8', 'i >= 9', None, None, None),
            ('ArchFlow_ptyDev', 'd >= 2048', 'd >= 2049', None, None, None),
            ('TtyDetachChecked', 'v != node', 'v == node', 'TtyNodesFlow',
             'eq entry node (write64 slot z (lit 0x1) (write64 node z z (ret (lit 0x1)))) bad',
             'eq entry node bad (write64 slot z (lit 0x1) (write64 node z z (ret (lit 0x1))))'),
            ('TtyAttachChecked', 'v > 1', 'v > 2', 'TtyNodesFlow',
             'lt (lit 0x1) entry', 'lt (lit 0x2) entry'),
            ('TtyAttachChecked', 'v != 0 goto bad', 'v != 1 goto bad', 'TtyNodesFlow',
             'eq current z', 'eq current (lit 0x1)'),
            ('TtyAttachChecked', 'store64 node path\nstore64 slot node',
             'store64 slot node\nstore64 node path', 'TtyNodesFlow',
             'write64 node z path (write64 slot z node', 'write64 slot z node (write64 node z path'),
            ('TtyDetachChecked', 'store64 slot 1\nstore64 node 0',
             'store64 node 0\nstore64 slot 1', 'TtyNodesFlow',
             'write64 slot z (lit 0x1) (write64 node z z', 'write64 node z z (write64 slot z (lit 0x1)'),
        ):
            with self.subTest(change=before):
                profile.write_bytes(pinned)
                for module in ('TtyNodes', 'TtyNodesFlow'):
                    src = HERE / (module + '.form')
                    text = src.read_text()
                    if module == 'TtyNodes' or module == flow:
                        a, b = (before, after) if module == 'TtyNodes' else (old, new)
                        self.assertEqual(text.count(a), 1)
                        text = text.replace(a, b)
                    (root / src.name).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module TtyNodes [0-9a-f]{64}$',
                                         b'module TtyNodes ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
