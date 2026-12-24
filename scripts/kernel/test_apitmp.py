"""Private-mount anonymous file boundaries. Run with --kvm or --tcg."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, LOADER, archive, copy_public

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failed line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define PUBLISH(fd, path) linkat(fd, "", AT_FDCWD, path, AT_EMPTY_PATH)
int main(int argc, char **argv) {
    CHECK(argc == 2);
    int root = !strcmp(argv[1], "root"), ordinary = !strcmp(argv[1], "ordinary");
    int guest = root || ordinary;
    CHECK(!chdir(guest ? "/tmp" : "."));
    int tmp = open(".", O_TMPFILE | O_RDWR, 0600);
    CHECK(tmp >= 0);
    if (root) {
        CHECK(open("/run", O_TMPFILE | O_RDWR, 0600) == -1 && errno == EOPNOTSUPP);
        CHECK(open("/dev/shm", O_TMPFILE | O_RDWR, 0600) == -1 && errno == EOPNOTSUPP);
        CHECK(PUBLISH(tmp, "/run/rejected") == -1 && errno == EXDEV);
        CHECK(PUBLISH(tmp, "/dev/shm/rejected") == -1 && errno == EXDEV);
    }
    CHECK(PUBLISH(tmp, "first") == 0);
    int retry = PUBLISH(tmp, "again");
    if (root || !strcmp(argv[1], "bad-grant")) CHECK(retry == -1 && errno == EXDEV);
    else CHECK(retry == 0);
    const char *primary = root ? "/run/primary" : "primary";
    const char *alias = root ? "/run/alias" : "alias";
    int fd = open(primary, O_CREAT | O_EXCL | O_RDWR, 0600);
    CHECK(fd >= 0 && !link(primary, alias) && !unlink(primary));
    int result = PUBLISH(fd, "escaped");
    if (root || !strcmp(argv[1], "bad-alias")) CHECK(result == -1 && errno == EXDEV);
    else CHECK(result == 0);
    struct stat st;
    CHECK(!stat(alias, &st) && st.st_nlink == (root ? 1 : 2));
    CHECK(!unlink(alias));
    if (root) CHECK(PUBLISH(fd, "gone") == -1 && errno == ENOENT);
    printf("apitmp:%s\n", argv[1]);
    return 37;
}
'''


class ApiTmp(unittest.TestCase):
    backend = None

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()

    def compile(self, binary):
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.base, env=dict(ENV, TMPDIR=str(self.base)),
                       timeout=20, check=True)

    def test_native(self):
        binary = self.base / 'probe'
        self.compile(binary)
        for mode in ('native', 'bad-grant', 'bad-alias'):
            cwd = self.base / mode
            cwd.mkdir()
            result = subprocess.run([binary, mode], cwd=cwd, env=ENV, capture_output=True, timeout=10)
            if mode == 'native':
                self.assertEqual((result.returncode, result.stdout), (37, b'apitmp:native\n'))
            else:
                self.assertEqual(result.returncode, 1)
                self.assertTrue(result.stdout.startswith(b'failed line '), result.stdout)

    def test_guest(self):
        root = self.base / 'root'
        image = self.base / 'boot.cpio'
        for directory in ('lib64', 'usr/lib', 'proc', 'tmp'):
            (root / directory).mkdir(parents=True)
        copy_public(Path(LOADER), root / LOADER[1:])
        copy_public(Path('/usr/lib/libc.so.6'), root / 'usr/lib/libc.so.6')
        self.compile(root / 'init')
        archive(root, image)
        for backend in ((self.backend,) if self.backend else ('--kvm', '--tcg')):
            for mode, flags in [('ordinary', []), ('root', ['--root'])]:
                with self.subTest(backend=backend, mode=mode):
                    args = [KERNEL, backend, '--report', '--memory', '512', '--initramfs', image,
                            *flags, '--', '/init', mode]
                    result = subprocess.run(args, cwd=self.base, env=ENV, input=b'',
                                            capture_output=True, timeout=600)
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (37, BANNER + f'apitmp:{mode}\n\nForm Kernel: exit 0x25 \n'.encode(), b''))

    def test_repinned(self):
        for name in ('Architecture', 'Frame', 'Words', 'MemFile', 'MemFileFlow', 'MemFileLaw'):
            shutil.copy(HERE / (name + '.form'), self.base)
        profile = self.base / 'Architecture.form'
        module = self.base / 'MemFile.form'
        plan = self.base / 'MemFileFlow.form'
        frame = self.base / 'frame'
        baseline, body, flow = profile.read_text(), module.read_text(), plan.read_text()

        def check():
            return subprocess.run([FORM, '--proof-frame', module.name, frame],
                                  cwd=self.base, capture_output=True, timeout=30)

        admitted = check()
        self.assertEqual(admitted.returncode, 0, admitted.stderr)
        original = frame.read_bytes()
        self.assertTrue(original)
        for law, before, after, old, new in (
            ('TempDirectory', 'apiSide p\nif ok != 0', 'apiSide p\nif ok != 3',
             'eq zone z\n      (eq', 'eq zone (lit 0x3)\n      (eq'),
            ('TempTarget', 'apiSide dst\nif v != 0', 'apiSide dst\nif v != 4',
             'eq zone z search', 'eq zone (lit 0x4) search'),
            ('TempTarget', 'if v != 0 goto inspect', 'if v != 1 goto inspect',
             'eq uid z grant', 'eq uid (lit 0x1) grant'),
            ('TempTarget', 'if v != 128 goto cross', 'if v != 0 goto cross',
             'eq tag (lit 0x80) inspect', 'eq tag z inspect'),
        ):
            with self.subTest(change=after):
                self.assertEqual(body.count(before), 1)
                self.assertEqual(flow.count(old), 1)
                module.write_text(body.replace(before, after))
                plan.write_text(flow.replace(old, new))
                profile.write_text(baseline)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(r'(?m)^module MemFile [0-9a-f]{64}$',
                                         'module MemFile ' + digest[1].decode(), baseline)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertIn(f'declaration {law} failed type checking'.encode(), rejected.stderr)
                self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    ApiTmp.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
