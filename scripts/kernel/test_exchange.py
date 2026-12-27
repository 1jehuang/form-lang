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
             'read64 state (lit 0x28) (fun (limit : V) =>\n  read64 entry',
             'read64 state (lit 0x20) (fun (limit : V) =>\n  read64 entry'),
            ('Guard', 'nsReserved p', 'nsReserved entry', 'reserved p', 'reserved entry'),
            ('Guard', 'nsInside root p', 'nsInside p root', 'inside volume p', 'inside p volume'),
            ('Guard', 'x = call volumeChild entry', 'x = call volumeChild p',
             'read64 child entry (ret z)', 'read64 child p (ret z)'),
            ('Leaf', 'payload = load64 leaf 8', 'payload = load64 leaf 16',
             'read node (lit 0x8) data', 'read node (lit 0x10) data'),
            ('Leaf', 'mode = load64 leaf 32', 'mode = load64 leaf 24',
             'read node (lit 0x20) (kind p)', 'read node (lit 0x18) (kind p)'),
            ('Leaf', 'if payload == 0 goto directory', 'if payload == 1 goto directory',
             'eq p z (dir m n)', 'eq p (lit 0x1) (dir m n)'),
            ('Leaf', 'if mode < 0x4000 goto bad', 'if mode < 0x3fff goto bad',
             'lt m (lit 0x4000) no', 'lt m (lit 0x3fff) no'),
            ('Leaf', 'if mode > 0x41ff goto bad', 'if mode > 0x4200 goto bad',
             'lt (lit 0x41ff) m no', 'lt (lit 0x4200) m no'),
            ('Leaf', 'if bytes != 0 goto bad', 'if bytes != 1 goto bad',
             'eq n z yes no', 'eq n (lit 0x1) yes no'),
            ('Leaf', 'if mode < 32768 goto bad', 'if mode < 32767 goto bad',
             'lt m (lit 0x8000)', 'lt m (lit 0x7fff)'),
            ('Leaf', 'if mode > 33279 goto bad', 'if mode > 33280 goto bad',
             'lt (lit 0x81ff) m', 'lt (lit 0x8200) m'),
            ('Leaf', 'if bytes > 2097152 goto bad', 'if bytes > 2097153 goto bad',
             'lt (lit 0x200000) n', 'lt (lit 0x200001) n'),
            ('Leaf', 'if bytes > 2048 goto bad', 'if bytes > 2049 goto bad',
             'lt (lit 0x800) n', 'lt (lit 0x801) n'),
            ('Leaf', 'if bytes == 0 goto bad', 'if bytes == 1 goto bad',
             'eq n z no (lt (lit 0x800)', 'eq n (lit 0x1) no (lt (lit 0x800)'),
            ('Parent', 'call nsUp path n', 'call nsUp path 1', 'up path len', 'up path (lit 0x1)'),
            ('Parent', 'p = p + 8192', 'p = p + 4096', 'lit 0x2000)', 'lit 0x1000)'),
            ('Parent', 'store8 x 0', 'store8 x 1', 'write8 (plus scratch n) z z',
             'write8 (plus scratch n) z (lit 0x1)'),
            ('Parent', '0xf0c0', '0xf040', 'lit 0xf0c0', 'lit 0xf040'),
            ('Swap', 'call exParent b', 'call exParent a', 'parent b', 'parent a'),
            ('Swap', 'if left == right goto allowed', 'if left == left goto allowed',
             'eq src dst choose', 'eq src src choose'),
            ('Swap', 'y = load64 target 32', 'y = load64 entry 32',
             'writable target choose', 'writable entry choose'),
            ('Swap', 'load64 entry 8', 'load64 entry 16', 'read64 entry (lit 0x8)', 'read64 entry (lit 0x10)'),
            ('Swap', 'y = load64 target 8', 'y = load64 target 16',
             'read64 target (lit 0x8)', 'read64 target (lit 0x10)'),
            ('Swap', 'call exTrees a b', 'call exTrees b a', 'trees a b', 'trees b a'),
            ('Swap', 'x = 0 -% 2', 'x = 0 -% 1', 'target z (ret (wrap z (lit 0x2)',
             'target z (ret (wrap z (lit 0x1)'),
            ('Swap', 'nsExchangeCheck target', 'nsExchangeCheck entry', 'guard target', 'guard entry'),
            ('Swap', 'y = load64 target 40', 'y = load64 target 8',
             'read64 target (lit 0x28)', 'read64 target (lit 0x8)'),
            ('Swap', 'nsSlot b', 'nsSlot a', 'slot b', 'slot a'),
            ('Swap', 'store64 entry b', 'store64 entry a', 'store entry z b', 'store entry z a'),
            ('Swap', 'store64 target a', 'store64 target a 8', 'store target z a', 'store target (lit 0x8) a'),
            ('Swap', 'store64 left target', 'store64 left 1', 'store left z target', 'store left z (lit 0x1)'),
            ('Swap', 'store64 right entry', 'store64 right target', 'store right z entry', 'store right z target'),
            ('Roots', 'nsInside a b', 'nsInside b a', 'inside a b', 'inside b a'),
            ('Roots', 'nsInside b a', 'nsInside a b', 'inside b a', 'inside a b'),
            ('Roots', 'hit = 0 -% 22', 'hit = 0 -% 21', 'lit 0x16', 'lit 0x15'),
            ('Roots', 'phase = 0', 'phase = 1', 'limit z z z z', 'limit (lit 0x1) z z z'),
            ('Scan', 'nsInside a p', 'nsInside b p', 'inside a p', 'inside b p'),
            ('Scan', 'nsInside b p', 'nsInside p b', 'inside b p', 'inside p b'),
            ('Scan', 'stem = na', 'stem = nb', 'step row p na b nb', 'step row p nb b nb'),
            ('Scan', 'dst = a', 'dst = b', 'step row p nb a na', 'step row p nb b na'),
            ('Scan', 'pool = call kAlloc bytes', 'pool = call kAlloc i', 'alloc bytes', 'alloc i'),
            ('Scan', 'if phase == 2', 'if phase == 1', 'eq phase (lit 0x2)', 'eq phase (lit 0x1)'),
            ('Scan', 'phase = phase + 1', 'phase = phase + 2', 'plus phase one', 'plus phase (lit 0x2)'),
            ('Row', 'hit = load64 row 40', 'hit = load64 row 32',
             'read64 row (lit 0x28)', 'read64 row (lit 0x20)'),
            ('Row', 'total > 4096', 'total > 4097', 'lit 0x1000', 'lit 0x1001'),
            ('Row', 'nsInside s dst', 'nsInside s p',
             'inside volume dst', 'inside volume p'),
            ('Row', 'hit == 0 goto priced', 'hit == 1 goto priced',
             'eq onDisk z pay child', 'eq onDisk one pay child'),
            ('Row', 'nsExchangeCheck row', 'nsExchangeCheck dst',
             'eligible row', 'eligible dst'),
            ('Row', 'hit != 0 goto blocked', 'hit != 1 goto blocked',
             'eq code z', 'eq code one'),
            ('Row', 'total > 2057', 'total > 2058',
             'lit cawNeed', 'lit 0x80a'),
            ('Row', 'total > 2057', 'total > 2056',
             'lit cawNeed', 'lit 0x808'),
            ('Row', 'hit = 0 -% 36', 'hit = 0 -% 35',
             'let tooLong := ret (wrap z (lit 0x24))', 'let tooLong := ret (wrap z (lit 0x23))'),
            ('Row', 'bytes = bytes + total', 'bytes = bytes + base', 'plus bytes total', 'plus bytes base'),
            ('Row', 'if phase == 1 goto detach', 'if phase == 0 goto detach',
             'eq phase one detach', 'eq phase z detach'),
            ('Row', 'slot = call nsSlot p\nstore64 slot 1', 'slot = call nsSlot p\nstore64 slot 0',
             'store old z one', 'store old z z'),
            ('Row', 'kCopy pool dst base', 'kCopy pool p base', 'copy pool dst base', 'copy pool p base'),
            ('Row', 'kCopy q p len\nslot = call nsSlot pool', 'kCopy q p base\nslot = call nsSlot pool',
             'plus p stem) len', 'plus p stem) base'),
            ('Row', 'nsSlot pool', 'nsSlot dst', 'slot pool', 'slot dst'),
            ('Row', 'store64 row pool', 'store64 row dst', 'store row z pool', 'store row z dst'),
            ('Row', 'pool = pool + total', 'pool = pool + stem', 'plus pool total', 'plus pool stem'),
        )
        root = self.cwd
        for peer in src.glob('*.form'):
            shutil.copyfile(peer, root / peer.name)
        frame = root / 'frame'

        def check():
            return subprocess.run([compiler, '--proof-frame', 'Exchange.form', frame],
                                  cwd=root, capture_output=True, text=True, timeout=600)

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
