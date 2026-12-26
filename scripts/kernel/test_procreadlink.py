"""Live self links: native Linux comparison and paired proof mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <sys/stat.h>
#include <sys/syscall.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int live(const char *name, int fd, const char *tail, int mode) {
    char cwd[4096], path[4128], buf[4128];
    struct stat a, b;
    CHECK(getcwd(cwd, sizeof cwd));
    int n = snprintf(path, sizeof path, "%s%s", cwd, tail);
    CHECK(n > 2 && n < sizeof buf);
    memset(buf, '!', sizeof buf);
    CHECK(syscall(SYS_readlink, name, buf, sizeof buf) == n);
    CHECK(!memcmp(buf, path, n) && buf[n] == '!');
    memset(buf, '!', sizeof buf);
    CHECK(readlinkat(-1, name, buf, 2) == 2 && !memcmp(buf, path, 2) && buf[2] == '!');
    CHECK(syscall(SYS_readlink, name, buf, 0) == -1 && errno == EINVAL);
    CHECK(syscall(SYS_readlinkat, -1, name, (void*)1, 2) == -1 && errno == EFAULT);
    CHECK(!syscall(SYS_fstat, fd, &a));
    CHECK(!syscall(SYS_stat, name, &b));
    CHECK(a.st_ino == b.st_ino && a.st_mode == b.st_mode && a.st_size == b.st_size);
    CHECK(!fstatat(-1, name, &b, 0) && b.st_ino == a.st_ino);
    CHECK(!syscall(SYS_lstat, name, &b) && b.st_mode == (S_IFLNK | mode));
    CHECK(b.st_size == (mode == 0777 ? 0 : 64));
    CHECK(!fstatat(-1, name, &b, AT_SYMLINK_NOFOLLOW) && S_ISLNK(b.st_mode));
    return 0;
}
static int missing(const char *name) {
    char b[16]; struct stat s;
    return readlink(name,b,sizeof b) == -1 && errno == ENOENT &&
           stat(name,&s) == -1 && errno == ENOENT && lstat(name,&s) == -1 && errno == ENOENT;
}
int main(void) {
    CHECK(!mkdir("proc-test",0700) && !chdir("proc-test"));
    int dir = open(".", O_DIRECTORY|O_RDONLY|O_CLOEXEC);
    int fd = open("before", O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC,0600);
    CHECK(dir >= 0 && fd >= 0 && write(fd,"xyz",3) == 3);
    CHECK(dup3(fd,255,O_CLOEXEC) == 255 && dup3(dir,40,O_CLOEXEC) == 40);
    CHECK(fcntl(255,F_GETFD) == FD_CLOEXEC);
    CHECK(!live("/proc/self/cwd",dir,"",0777));
    CHECK(!live("/proc/self/fd/40",40,"",0500));
    CHECK(!live("/proc/self/fd/255",255,"/before",0700));
    CHECK(!rename("before","after"));
    CHECK(!live("/proc/self/fd/255",fd,"/after",0700));
    CHECK(!close(255) && missing("/proc/self/fd/255"));
    CHECK(dup2(dir,255)==255 && !live("/proc/self/fd/255",dir,"",0500));
    CHECK(missing("/proc/self/fd/0255") && missing("/proc/self/fd/040"));
    CHECK(missing("/proc/self/fd/256") && missing("/proc/self/fd/4294967336"));
    CHECK(missing("/proc/self/fd/+40") && missing("/proc/self/fd/40x"));
    CHECK(missing("/proc/self/fd/4:") && missing("/proc/self/fd/-1"));
    puts("proc ok");
    return 0;
}
'''


class ProcReadlink(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def probe(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'proc ok\n')
        return binary, native

    def test_native(self):
        self.probe()

    def test_guest(self):
        binary, native = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for file in HERE.glob('*.form'):
            shutil.copyfile(file, self.cwd / file.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        source, plans = self.cwd / 'Stat.form', self.cwd / 'StatFlow.form'
        code, flow = source.read_text(), plans.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Stat.form', frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        # Change executable and plan together, keeping the independent laws.
        for failed, old, new, pair in [
            ('ProcDecimalChecked', 'if a == 0 goto bad', 'if a == 1 goto bad',
             ('eq a z bad (lt b ten', 'eq a (lit 0x1) bad (lt b ten')),
            ('ProcDecimalChecked', 'if n >= 256 goto bad', 'if n >= 257 goto bad',
             ('lt abc bound', 'lt abc (lit 0x101)')),
            ('ProcDecimalChecked', 'c = load8 p 3', 'c = load8 p 2',
             ('read8 p (lit StatWordThree) (fun (endByte', 'read8 p (lit StatWordTwo) (fun (endByte')),
            ('ProcLiveChecked', 'if num >= 256 goto bad', 'if num >= 257 goto bad',
             ('lt num (lit 0x100) (fdLookup', 'lt num (lit 0x101) (fdLookup')),
            ('ProcLiveChecked', 'v = load64 entry 24', 'v = load64 entry 16',
             ('read64 entry (lit StatWordOff24Word) (fun (kind', 'read64 entry (lit 0x10) (fun (kind')),
            ('ArchFlow_statCall_supported', 'if tmp != node goto missing', 'if tmp == node goto missing', None),
            ('ArchFlow_statCall_supported', 'node = load64 tmp 24', 'node = load64 tmp 16', None),
            ('ArchFlow_statIndex', 'if q != 0 goto cwd', 'if q == 0 goto cwd', None),
            ('ArchFlow_statCall_supported', 'if entry == 0 goto missing', 'if entry != 0 goto missing', None),
        ]:
            with self.subTest(change=new):
                self.assertEqual(code.count(old), 1, old)
                source.write_text(code.replace(old, new))
                if pair:
                    self.assertEqual(flow.count(pair[0]), 1)
                plans.write_text(flow.replace(*pair) if pair else flow)
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {failed} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
