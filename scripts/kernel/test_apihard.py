"""Hard link publication across private root-image mount boundaries."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

if __package__:
    from . import test_initramfs
else:
    import test_initramfs

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(int argc, char **argv) {
    int guest = argc == 2 && !strcmp(argv[1], "guest");
    struct stat a, b;
    int fd = open("base", O_CREAT | O_EXCL | O_RDWR, 0600);
    CHECK(fd >= 0 && !close(fd));
    CHECK(!symlink("base", "sym"));
    CHECK(!link("base", "alias"));
    CHECK(!linkat(AT_FDCWD, "sym", AT_FDCWD, "sym2", 0));
    CHECK(!lstat("sym2", &a) && S_ISLNK(a.st_mode) && a.st_nlink == 2);
    if (guest) {
        CHECK(link("base", "/run/blocked") == -1 && errno == EXDEV);
        CHECK(linkat(AT_FDCWD, "sym", AT_FDCWD, "/run/blocked", 0) == -1 && errno == EXDEV);
        CHECK(lstat("/run/blocked", &b) == -1 && errno == ENOENT);
        fd = open("/run/local", O_CREAT | O_EXCL | O_RDWR, 0600);
        CHECK(fd >= 0 && !close(fd));
        CHECK(!link("/run/local", "/run/alias"));
        CHECK(link("/run/local", "blocked") == -1 && errno == EXDEV);
        CHECK(link("/run/local", "/dev/shm/blocked") == -1 && errno == EXDEV);
        CHECK(!stat("/run/local", &b) && b.st_nlink == 2);
    } else {
        /* Anonymous shmem supplies a distinct mount without host path dependencies. */
        fd = memfd_create("foreign", 0);
        CHECK(fd >= 0);
        CHECK(linkat(fd, "", AT_FDCWD, "blocked", AT_EMPTY_PATH) == -1 && errno == EXDEV);
        CHECK(!close(fd));
    }
    CHECK(lstat("blocked", &b) == -1 && errno == ENOENT);
    CHECK(!lstat("sym", &b) && a.st_ino == b.st_ino && b.st_nlink == 2);
    CHECK(!stat("base", &a) && !stat("alias", &b) && a.st_ino == b.st_ino && b.st_nlink == 2);
    puts("apihard ok");
    return 0;
}
'''


class ApiHard(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'apihard ok\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        image = self.cwd / 'root.cpio'
        record = test_initramfs.record
        dirs = (b'dev', b'dev/shm', b'run', b'sys', b'sys/fs', b'sys/fs/cgroup', b'dev/pts')
        image.write_bytes(b''.join(record(name, mode=test_initramfs.DIR) for name in dirs) +
                          record(b'probe', binary.read_bytes(), 0o100755) + test_initramfs.END)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--root', '--report', '--memory', '256',
                                         '--initramfs', image, '--', '/probe', 'guest'],
                                        cwd=self.cwd, input=b'', capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout, result.stderr),
                                 (0, test_initramfs.BANNER + native + b'\nForm Kernel: exit 0x0 \n', b''))

    def test_repinned(self):
        for name in ('Architecture', 'Links', 'LinksFlow', 'UserAttrsFlow', 'UserAttrsLaw',
                     'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'Links.form'
        flow = self.cwd / 'LinksFlow.form'
        pinned, code, plan = profile.read_bytes(), source.read_text(), flow.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Links.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        guard = 'apiCross path dst'
        plan_guard = 'different path dst (fun (d : V) =>'
        for segment, before, after, coordinated in (
            ('hardAdmit', guard, 'apiCross path path', None),
            ('HardAdmitted', guard, 'apiCross path path',
             (plan_guard, 'different path path (fun (d : V) =>')),
            ('HardAdmitted', guard, 'apiCross dst dst',
             (plan_guard, 'different dst dst (fun (d : V) =>')),
            ('HardAdmitted', guard + '\nif x != 0', guard + '\nif x != 1',
             ('eq d z (attach', 'eq d (lit 0x1) (attach')),
            ('HardAdmitted', guard + '\nif x != 0 goto cross', guard + '\nif x != 0 goto exists',
             ('ret v)) cross)) cross', 'ret v)) (fail (lit 0x11)))) cross')),
        ):
            with self.subTest(segment=segment, mutation=after):
                profile.write_bytes(pinned)
                self.assertEqual(code.count(before), 1)
                source.write_text(code.replace(before, after))
                if coordinated:
                    self.assertIn(coordinated[0], plan.split("# Hard link induction")[0])
                flow.write_text(plan.replace(*coordinated, 1) if coordinated else plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Links [0-9a-f]{64}$',
                                         b'module Links ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                declaration = segment if coordinated else 'ArchFlow_' + segment
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
