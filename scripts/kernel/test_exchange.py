"""Compare renameat2 exchange to Linux and reject repinned code/plan drift."""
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
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define REQUIRE(e) do { if (!(e)) {printf("failed line %d errno %d\n", __LINE__, errno); return 1;} } while (0)
#define TRY(expr, expected) do { errno=0; long rc=(expr); if(rc<0) rc=-errno; \
    printf("%ld ",rc); REQUIRE(rc==(expected)); } while (0)
static int held(int fd, ino_t i, nlink_t n, char value) {
    char c;
    struct stat st;
    return !fstat(fd,&st) && st.st_ino==i && st.st_nlink==n && S_ISREG(st.st_mode)
        && pread(fd,&c,1,0)==1 && c==value;
}
static int named(const char *path, ino_t i, nlink_t n, char value) {
    int fd=open(path,O_RDONLY|O_NOFOLLOW);
    return fd>=0 && held(fd,i,n,value) && !close(fd);
}
#define MOVE(a,b,f) syscall(SYS_renameat2,AT_FDCWD,a,AT_FDCWD,b,f)
int main(void) {
    int a=open("a",O_RDWR|O_CREAT|O_EXCL,0600);
    int b=open("b",O_RDWR|O_CREAT|O_EXCL,0600);
    struct stat x,y,l;
    REQUIRE(a>=0 && b>=0 && write(a,"A",1)==1 && write(b,"B",1)==1);
    REQUIRE(!fstat(a,&x) && !fstat(b,&y));
    ino_t i=x.st_ino, j=y.st_ino;
    REQUIRE(i!=j && !link("a","alias"));
    TRY(MOVE("absent","b",2),-ENOENT);
    TRY(MOVE("a","absent",2),-ENOENT);
    TRY(MOVE("a","b",1),-EEXIST);
    TRY(MOVE("a","b",3),-EINVAL);
    TRY(MOVE("a","b",8),-EINVAL);
    TRY(MOVE("a","a",2),0);
    TRY(MOVE("a","alias",2),0);
    REQUIRE(named("a",i,2,'A') && named("alias",i,2,'A') && named("b",j,1,'B'));
    TRY(MOVE("a","b",2),0);
    REQUIRE(named("a",j,1,'B') && named("b",i,2,'A') && named("alias",i,2,'A'));
    REQUIRE(held(a,i,2,'A') && held(b,j,1,'B'));
    TRY(MOVE("alias","a",2),0);
    REQUIRE(named("alias",j,1,'B') && named("a",i,2,'A') && named("b",i,2,'A'));
    REQUIRE(!symlink("gone","sym") && !lstat("sym",&l));
    TRY(MOVE("sym","a",2),0);
    char buf[8];
    REQUIRE(!lstat("a",&x) && S_ISLNK(x.st_mode) && x.st_ino==l.st_ino);
    REQUIRE(readlink("a",buf,sizeof buf)==4 && !memcmp(buf,"gone",4));
    REQUIRE(named("sym",i,2,'A') && named("b",i,2,'A'));
    TRY(MOVE("alias","a",2),0);
    REQUIRE(!lstat("alias",&y) && S_ISLNK(y.st_mode) && y.st_ino==l.st_ino);
    REQUIRE(named("a",j,1,'B') && !unlink("sym") && named("b",i,1,'A'));
    REQUIRE(held(a,i,1,'A') && held(b,j,1,'B'));
    puts("ok");
    return 0;
}
'''


class Exchange(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'exchange'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(result.stdout.endswith(b'ok\n'))
        return binary, result.stdout

    def test_linux_reference(self):
        self.native()

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/exchange', binary, '--', '/exchange'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_exchange(self):
        src = HERE
        compiler = FORM
        cases = (
            ('Guard', 'load64 root 40', 'load64 root 32',
             'read64 state (lit 0x28)', 'read64 state (lit 0x20)'),
            ('Guard', 'nsReserved p', 'nsReserved entry', 'reserved p', 'reserved entry'),
            ('Guard', 'nsInside root p', 'nsInside p root', 'inside volume p', 'inside p volume'),
            ('Guard', 'load64 entry 8', 'load64 entry 16', 'lit 0x8', 'lit 0x10'),
            ('Swap', '0 -% 2', '0 -% 1', 'lit 0x2)', 'lit 0x1)'),
            ('Swap', 'nsExchangeCheck target', 'nsExchangeCheck entry', 'guard target', 'guard entry'),
            ('Swap', 'y = load64 target 40', 'y = load64 target 8',
             'read64 target (lit 0x28)', 'read64 target (lit 0x8)'),
            ('Swap', 'nsSlot b', 'nsSlot a', 'slot b', 'slot a'),
            ('Swap', 'store64 entry b', 'store64 entry a', 'store entry z b', 'store entry z a'),
            ('Swap', 'store64 target a', 'store64 target a 8', 'store target z a', 'store target (lit 0x8) a'),
            ('Swap', 'store64 left target', 'store64 left 1', 'store left z target', 'store left z (lit 0x1)'),
            ('Swap', 'store64 right entry', 'store64 right target', 'store right z entry', 'store right z target'),
        )
        root = self.cwd
        for name in ('Architecture', 'Exchange', 'ExchangeFlow', 'ExchangeLaw', 'RenameFlow', 'Logic', 'Words'):
            shutil.copyfile(src / (name + '.form'), root / (name + '.form'))
        frame = root / 'frame'

        def check():
            return subprocess.run([compiler, '--proof-frame', 'Exchange.form', frame],
                                  cwd=root, capture_output=True, text=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        profile = root / 'Architecture.form'
        original = profile.read_text()
        for law, proc, bad_proc, plan, bad_plan in cases:
            with self.subTest(change=bad_proc):
                profile.write_text(original)
                for name, old, new in (('Exchange.form', proc, bad_proc),
                                       ('ExchangeFlow.form', plan, bad_plan)):
                    text = (src / name).read_text()
                    self.assertEqual(text.count(old), 1)
                    (root / name).write_text(text.replace(old, new))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(r'(?m)^module Exchange [0-9a-f]{64}$',
                                         'module Exchange ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration Exchange{law}Checked failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
