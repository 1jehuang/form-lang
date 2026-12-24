"""Named FIFO creation, volatile namespace boundaries and plan mutations."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
#define FIFO(p,m) syscall(SYS_mknod, p, S_IFIFO | (m), 123)
int main(int argc, char **argv) {
    int guest = argc > 1;
    struct stat a, b;
    if (guest) CHECK(!chdir("/tmp"));
    umask(0027);
    CHECK(!FIFO("first", 0777));
    CHECK(!lstat("first", &a) && a.st_mode == (S_IFIFO|0750));
    CHECK(!a.st_size && !a.st_rdev && a.st_nlink == 1);
    ERR(FIFO("first", 0600), EEXIST);
    ERR(FIFO("first/child", 0600), ENOTDIR);
    ERR(FIFO("missing/item", 0600), ENOENT);
    ERR(syscall(SYS_mknod, (void *)1, S_IFIFO, 0), EFAULT);
    ERR(syscall(SYS_mknodat, -1, "child", S_IFIFO, 0), EBADF);
    CHECK(!mkdir("tree", 0700) && !mkdir("tree/sub", 0700));
    int fd = open("tree/sub", O_RDONLY|O_DIRECTORY);
    CHECK(fd >= 0);
    CHECK(!syscall(SYS_mknodat, fd, "child", S_IFIFO|0666, 0));
    ERR(syscall(SYS_mknodat, fd, "child", S_IFIFO, 0), EEXIST);
    CHECK(!close(fd));
    CHECK(!stat("tree/sub/child", &b) && b.st_mode == (S_IFIFO|0640) && !b.st_size);
    CHECK(!rename("first", "renamed"));
    CHECK(!stat("renamed", &b) && b.st_ino == a.st_ino && b.st_mode == a.st_mode);
    ERR(stat("first", &b), ENOENT);
    CHECK(!symlink("missing", "dangling"));
    ERR(FIFO("dangling", 0600), EEXIST);
    if (guest) {
        CHECK(!symlink("/persist", "alias"));
        ERR(FIFO("/persist/direct", 0600), EOPNOTSUPP);
        ERR(FIFO("alias/./pipe", 0600), EOPNOTSUPP);
        ERR(FIFO("special", 04777), EOPNOTSUPP);
        ERR(stat("special", &b), ENOENT);
        ERR(rename("renamed", "alias/pipe"), EOPNOTSUPP);
        CHECK(!stat("renamed", &b) && b.st_ino == a.st_ino);
        ERR(stat("/persist/pipe", &b), ENOENT);
        CHECK(!mkdir("/persist/empty", 0700));
        CHECK(!stat("/persist/empty", &a));
        ERR(rename("tree", "/tmp/../persist/empty"), EOPNOTSUPP);
        CHECK(!stat("/persist/empty", &b) && b.st_ino == a.st_ino);
        CHECK(!mkdir("/persistent", 0700));
        CHECK(!FIFO("/persistent/ok", 0600) && !unlink("/persistent/ok"));
    }
    CHECK(!rename("tree", "moved"));
    CHECK(!stat("moved/sub/child", &b) && b.st_mode == (S_IFIFO|0640));
    CHECK(!unlink("moved/sub/child") && !unlink("renamed"));
    ERR(stat("renamed", &b), ENOENT);
    if (guest) CHECK(!rename("moved", "/persist/empty"));
    puts("fifo names ok");
    return 0;
}
'''


class FifoNames(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'fifo names ok\n'))
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, expected = self.native()
        volume = self.cwd / 'volume'
        volume.mkdir(mode=0o700)
        result = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '512',
                                 '--volume', volume, '--elf', '/probe', binary,
                                 '--', '/probe', 'mounted'], cwd=self.cwd,
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n' + expected + b'\nForm Kernel: exit 0x0 \n'),
                         result.stderr)

    def test_repinned(self):
        from test_machine import FormApplications
        baseline = FormApplications._valid_frame(self, 'Names')
        originals = {file: (self.cwd / file).read_text()
                     for file in ('Architecture.form', 'Names.form', 'NamesFlow.form')}
        for old, new, plan, changed, law in (
            ('if flags == 0x1000 goto fifo', 'if flags == 0xa000 goto fifo',
             'eq typ (lit 0x1000) fifo', 'eq typ (lit 0xa000) fifo', b'NodAdmissionChecked'),
            ('ok = call nsInside data path\nif ok != 0 goto bad',
             'ok = call nsInside data path\nif ok != 1 goto bad',
             'inside root path (fun (hit : V) => eq hit z',
             'inside root path (fun (hit : V) => eq hit (lit 0x1)', b'NodAdmissionChecked'),
            ('mode = mode | 0x1000', 'mode = mode | 0x8000',
             'bor (band mode (lit 0x1ff)) (lit 0x1000)',
             'bor (band mode (lit 0x1ff)) (lit 0x8000)', b'NodAdmissionChecked'),
            ('mask = mask ^ 511', 'mask = mask ^ 510',
             'bxor mask (lit 0x1ff)', 'bxor mask (lit 0x1fe)', b'FifoInstallChecked'),
            ('if mode == 0x1000 goto volatileNode', 'if mode == 0xa000 goto volatileNode',
             '(lit 0x1000) (inside root dest ret)', '(lit 0xa000) (inside root dest ret)',
             b'SocketModeChecked'),
        ):
            with self.subTest(change=new):
                (self.cwd / 'Architecture.form').write_text(originals['Architecture.form'])
                for file, a, b in [('Names.form', old, new), ('NamesFlow.form', plan, changed)]:
                    self.assertEqual(originals[file].count(a), 1)
                    (self.cwd / file).write_text(originals[file].replace(a, b))
                FormApplications._assert_repinned_rejected(self, baseline, law)


if __name__ == '__main__':
    unittest.main()
