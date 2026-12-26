"""VM-only console probe. Run with --kvm or --tcg, or --native for Form controls."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from test_ownerabi import BANNER, ENV, KERNEL, LOADER, archive, copy_public, run

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'

# Never execute this program on the host, even inside a sandbox.
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/sysmacros.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))

int main(int argc, char **argv) {
    CHECK(argc == 2 && getpid() == 1);
    unsigned id = !strcmp(argv[1], "0") ? 0 : 1000;
    CHECK(getuid() == id);
    const char *path = "/dev/console";
    struct stat st, meta;
    CHECK(!stat(path, &st) && st.st_mode == (S_IFCHR|0600));
    CHECK(st.st_rdev == makedev(5, 1) && !st.st_size);
    CHECK(!stat("/dev/tty", &meta) && meta.st_rdev == makedev(5, 0));
    ERR(open(path, O_DIRECTORY), ENOTDIR);
    int fd = open(path, O_PATH);
    CHECK(fd >= 0 && !fstat(fd, &meta) && meta.st_ino == st.st_ino);
    CHECK(meta.st_rdev == st.st_rdev && meta.st_mode == st.st_mode);
    ERR(write(fd, "x", 1), EBADF);
    CHECK(!close(fd));
    if (id) {
        ERR(open(path, O_RDONLY), EACCES);
        ERR(open(path, O_WRONLY), EACCES);
        ERR(open(path, O_RDWR), EACCES);
    } else {
        fd = open(path, O_RDWR|O_NOCTTY);
        CHECK(fd >= 0 && !fstat(fd, &meta) && meta.st_ino == st.st_ino);
        CHECK(meta.st_rdev == st.st_rdev && meta.st_mode == st.st_mode);
        unsigned char *page = mmap(NULL, 8192, PROT_READ|PROT_WRITE,
                                   MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
        CHECK(page != MAP_FAILED && !mprotect(page + 4096, 4096, PROT_NONE));
        const unsigned long cmds[] = {TCGETS, 0x802c542aUL, TIOCGWINSZ};
        const unsigned sizes[] = {36, 44, 8};
        const unsigned raw[11] = {[2] = 0xbf, [9] = 38400, [10] = 38400};
        const unsigned window[2] = {24 | (80 << 16), 0};
        for (unsigned i = 0; i < 3; ++i) {
            unsigned n = sizes[i];
            unsigned char *out = page + 4096 - n;
            memset(out - 1, 0xa5, n + 1);
            ERR(ioctl(1, cmds[i], out), ENOTTY);
            ERR(ioctl(2, cmds[i], out), ENOTTY);
            ERR(ioctl(fd, cmds[i], page + 4096), EFAULT);
            ERR(ioctl(fd, cmds[i], out + 1), EFAULT);
            for (unsigned j = 0; j < n; ++j) CHECK(out[j] == 0xa5);
            CHECK(!ioctl(fd, cmds[i], out));
            CHECK(out[-1] == 0xa5 && !memcmp(out, i == 2 ? window : raw, n));
        }
        ERR(ioctl(fd, TCSETS, page), ENOTTY);
        ERR(ioctl(fd, 0x402c542bUL, page), ENOTTY);
        ERR(ioctl(fd, TIOCSWINSZ, page), ENOTTY);
        ERR(ioctl(fd, 0x80045430UL, page), ENOTTY);
        CHECK(!munmap(page, 8192));
        char c = 'x';
        CHECK(!read(fd, &c, 1) && c == 'x');
        ERR(lseek(fd, 0, SEEK_SET), ESPIPE);
        ERR(ftruncate(fd, 1), EROFS);
        ERR(pwrite(fd, "x", 1, 0), ESPIPE);
        CHECK(write(fd, "pid1\n", 5) == 5 && !close(fd));
        CHECK(!stat(path, &meta) && !meta.st_size && meta.st_rdev == st.st_rdev);
    }
    printf("console:%u\n", id);
    return 37;
}
'''


def compile_probe(root):
    subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', root / 'init'],
                   input=PROBE.encode(), env=dict(ENV, TMPDIR=str(root.parent)),
                   cwd=root.parent, timeout=20, check=True)


def expected(uid, report=False):
    out = f'console:{uid}\n'.encode()
    err = b'pid1\n' if uid == 0 else b''
    if report:
        return 37, BANNER + err + out + b'\nForm Kernel: exit 0x25 \n', b''
    return 37, out, err


class ConsoleNode(unittest.TestCase):
    backend = None

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()

    def test_native(self):
        root = self.base / 'root'
        root.mkdir()
        compile_probe(root)
        self.assertEqual(expected(0)[2], b'pid1\n')
        self.assertEqual(expected(1000)[2], b'')
        self.assertNotIn(b'pid1', expected(0)[1])

    def test_guest(self):
        if self.backend == '--native':
            self.skipTest('VM disabled')
        root = self.base / 'root'
        image = self.base / 'boot.cpio'
        for directory in ('lib64', 'usr/lib', 'proc', 'tmp'):
            (root / directory).mkdir(parents=True)
        copy_public(Path(LOADER), root / LOADER[1:])
        copy_public(Path('/usr/lib/libc.so.6'), root / 'usr/lib/libc.so.6')
        compile_probe(root)
        archive(root, image)
        for backend in ((self.backend,) if self.backend else ('--kvm', '--tcg')):
            for uid, options in ((1000, []), (0, ['--root'])):
                with self.subTest(backend=backend, uid=uid):
                    args = [KERNEL, backend, '--report', '--memory', '512', '--initramfs',
                            image, *options, '--', '/init', str(uid)]
                    self.assertEqual(run(args, self.base, 60), expected(uid, report=True))
                    # Without framing the console channel is stderr, never stdout.
                    args.remove('--report')
                    self.assertEqual(run(args, self.base, 60), expected(uid))

    def test_repinned_boot_laws(self):
        self.repinned('TtyNodes', (
            ('SysBoot', 'v != 0 goto restricted', 'v != 1 goto restricted',
             'eq paired (lit 0x0)', 'eq paired (lit 0x1)'),
            ('SysBoot', 'v == 0 goto restricted', 'v == 1 goto restricted',
             'eq ptr (lit 0x0) locked', 'eq ptr (lit 0x1) locked'),
            ('SysBoot', '0x314942414d524f46', '0x324942414d524f46',
             '0x314942414d524f46', '0x324942414d524f46'),
            ('SysBoot', '0x21b6 p 0 0\ngoto registered', '0x2180 p 0 0\ngoto registered',
             '0x21b6) systemDev', '0x2180) systemDev'),
            ('SysBoot', 'restricted:\nv = call nsAdd p 0x2180', 'restricted:\nv = call nsAdd p 0x21b6',
             '0x2180) systemDev', '0x21b6) systemDev'),
            ('SysBoot', 'restricted:\nv = call nsAdd p 0x2180 p 0 0', 'restricted:\nv = call nsAdd p 0x2180 p 0 1',
             '0x2180) systemDev z z', '0x2180) systemDev z (lit 0x1)'),
            ('SysBoot', 'p = addr fbPath\nv = call nsAdd p 0x2180', 'p = addr fbPath\nv = call nsAdd p 0x21b6',
             '0x2180) fbPath', '0x21b6) fbPath'),
            ('SysDev', 'return 0x1d00', 'return 0x501', 'ret (lit 0x1d00)', 'ret (lit 0x501)'),
            ('SysDev', 'return 0x500', 'return 0x501', 'ret (lit 0x500)', 'ret (lit 0x501)'),
            ('SysDev', '0x501', '0x500', '0x501', '0x500'),
        ))

    def test_repinned_open_laws(self):
        self.repinned('TtyState', (
            ('PtySource', 'v != 0 goto restricted', 'v != 1 goto restricted',
             'eq paired (lit 0x0)', 'eq paired (lit 0x1)'),
            ('PtySource', 'v == 0 goto restricted', 'v == 1 goto restricted',
             'eq ptr (lit 0x0) locked', 'eq ptr (lit 0x1) locked'),
            ('PtySource', '0x314942414d524f46', '0x324942414d524f46',
             '0x314942414d524f46', '0x324942414d524f46'),
            ('PtySource', 'fdInstall num node flags 1', 'fdInstall num node flags 2',
             'node flags (lit 0x1) ret', 'node flags (lit 0x2) ret'),
            ('PtySource', 'h == p goto framebuffer', 'h == node goto framebuffer',
             'eq h4 fbPath', 'eq h4 node'),
            ('PtySource', 'p != 0 goto denied', 'p != 1 goto denied',
             'eq fbUid (lit 0x0)', 'eq fbUid (lit 0x1)'),
            ('PtySource', 'h == p goto systemDev', 'h == node goto systemDev',
             'eq h4 ttySystem', 'eq h4 node'),
            ('PtySource', 'v = call imageUid\nif v != 0 goto denied', 'v = call imageUid\nif v != 1 goto denied',
             'eq uid (lit 0x0)', 'eq uid (lit 0x1)'),
            ('PtySource', 'fdInstall num node flags 2', 'fdInstall num node flags 1',
             'node flags (lit 0x2)', 'node flags (lit 0x1)'),
            ('PtySource', 'fdInstall num node flags 2\nif v != num goto result', 'fdInstall num node flags 2\nif v != flags goto result',
             'node flags (lit 0x2) (fun (fd : V) => eq fd num', 'node flags (lit 0x2) (fun (fd : V) => eq fd flags'),
            ('PtySource', 'p == 0 goto missing', 'p == 1 goto missing',
             'eq desc (lit 0x0)', 'eq desc (lit 0x1)'),
            ('PtySource', 'store64 p output 8', 'store64 p 1 8',
             'write64 desc (lit 0x8) output', 'write64 desc (lit 0x8) (lit 0x1)'),
        ))

    def repinned(self, module, cases):
        for src in HERE.glob('*.form'):
            shutil.copyfile(src, self.base / src.name)
        profile = self.base / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.base / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', module + '.form', frame], cwd=self.base,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for law, before, after, old, new in cases:
            with self.subTest(change=before):
                profile.write_bytes(pinned)
                for name, a, b in ((module, before, after), (module + 'Flow', old, new)):
                    src = HERE / (name + '.form')
                    text = src.read_text()
                    self.assertEqual(text.count(a), 1)
                    (self.base / src.name).write_text(text.replace(a, b))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                prefix = b'module ' + module.encode() + b' '
                updated, count = re.subn(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$', prefix + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)

    def test_repinned_output_laws(self):
        self.repinned('TtyControl', (
            ('TtyControlSafe', 'v == 2 goto output', 'v == 1 goto output',
             'eq kind (lit 0x2) output', 'eq kind (lit 0x1) output'),
            ('TtyControlSafe', 'v != master goto notty', 'v != h goto notty',
             'eq data marker', 'eq data node'),
            ('TtyControlSafe', 'userOk arg 44 1', 'userOk arg 36 1',
             'checked (lit 0x2c)', 'checked (lit 0x24)'),
            ('TtyControlSafe', 'userOk arg 36 1', 'userOk arg 32 1',
             'checked (lit 0x24)', 'checked (lit 0x20)'),
            ('TtyControlSafe', 'userOk arg 8 1', 'userOk arg 4 1',
             'checked (lit 0x8)', 'checked (lit 0x4)'),
            ('TtyControlSafe', 'store32 arg 0xbf', 'store32 arg 0xbe',
             '(lit 0xbf)', '(lit 0xbe)'),
        ))

    def test_repinned_output_route(self):
        self.repinned('Fd', (
            ('ConsoleRouteChecked', 'node == 0 goto notty', 'node == 1 goto notty',
             'eq node z notty (tty', 'eq node one notty (tty'),
        ))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--native', '--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    ConsoleNode.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
