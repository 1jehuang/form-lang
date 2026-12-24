"""Detach an empty cwd without following a replacement."""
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
#include <string.h>
int main(int argc, char **argv) {
    char base[4096], path[4096], buf[4096];
    if (argc > 1) {
        CHECK(!chdir("/tmp"));
        CHECK(rmdir("/") == -1 && rmdir("/proc") == -1);
    }
    CHECK(getcwd(base, sizeof base));
    int parent = open(base, O_RDONLY | O_DIRECTORY);
    CHECK(parent >= 0);
    for (int i = 0; i < 2; i++) {
        CHECK(!mkdir("child", 0700) && !chdir("child"));
        CHECK(getcwd(path, sizeof path));
        ERR(rmdir("."), EINVAL);
        CHECK(rmdir("..") == -1);
        int file = open("entry", O_CREAT | O_WRONLY, 0600);
        CHECK(file >= 0 && !close(file));
        ERR(rmdir("entry"), ENOTDIR);
        ERR(rmdir(path), ENOTEMPTY);
        CHECK(!unlink("entry"));
        CHECK(!(i ? unlinkat(parent, "child", AT_REMOVEDIR) : rmdir(path)));
        ERR(syscall(SYS_getcwd, buf, sizeof buf), ENOENT);
        ERR(chdir(path), ENOENT);
        CHECK(!mkdir(path, 0700));
        ERR(syscall(SYS_getcwd, buf, sizeof buf), ENOENT);
        ERR(mkdir("stray", 0700), ENOENT);
        CHECK(!chdir(path) && getcwd(buf, sizeof buf) && !strcmp(path, buf));
        CHECK(!chdir(base) && !rmdir(path));
    }
    CHECK(!close(parent));
    puts("detach cwd ok");
    return 0;
}
'''


class DetachCwd(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'detach cwd ok\n'))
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
        for file, old, new in (
            ('Names.form', 'if ok == 0 goto bad\ngoto remove', 'if ok == 1 goto bad\ngoto remove'),
            ('NamesFlow.form', 'empty path (fun (ok : V) => eq ok (lit NamesZero) busy detach',
             'empty path (fun (ok : V) => eq ok (lit NamesOne) busy detach'),
        ):
            source = self.cwd / file
            text = source.read_text()
            self.assertEqual(text.count(old), 1)
            source.write_text(text.replace(old, new))
        FormApplications._assert_repinned_rejected(self, baseline, b'RemoveEmptyChecked')


if __name__ == '__main__':
    unittest.main()
