"""Native Linux and guest link/linkat ABI comparison, plus repinned proof mutations."""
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
#include <sys/xattr.h>
#include <unistd.h>
#define REQUIRE(e) do { if (!(e)) {printf("failed line %d errno %d\n", __LINE__, errno); return 1;} } while (0)
#define TRY(expr, expected) do { errno=0; long rc=(expr); if(rc<0) rc=-errno; \
    printf("%ld ",rc); REQUIRE(rc==(expected)); } while (0)
static int same(const char *p, ino_t i, nlink_t n) {
    struct stat s;
    return !stat(p,&s) && s.st_ino==i && s.st_nlink==n && S_ISREG(s.st_mode);
}
int main(void) {
    struct stat st;
    char c;
    int fd=open("base",O_RDWR|O_CREAT|O_EXCL,0600);
    REQUIRE(fd>=0 && !fstat(fd,&st) && st.st_nlink==1);
    ino_t i=st.st_ino;
    TRY(write(fd,"x",1),1);
    TRY(mkdir("sub",0700),0);
    int dir=open("sub",O_RDONLY|O_DIRECTORY);
    REQUIRE(dir>=0);
    TRY(syscall(SYS_link,"missing","next"),-ENOENT);
    TRY(syscall(SYS_link,"sub","next"),-EPERM);
    TRY(syscall(SYS_linkat,AT_FDCWD,"base",dir,"alias",2),-EINVAL);
    TRY(syscall(SYS_linkat,AT_FDCWD,"base",dir,"alias",0),0);
    TRY(syscall(SYS_link,"base","sub/alias"),-EEXIST);
    REQUIRE(same("base",i,2) && same("sub/alias",i,2));
    TRY(rename("base","sub/alias"),0);
    REQUIRE(same("base",i,2) && same("sub/alias",i,2));
    TRY(setxattr("sub/alias","user.link","v",1,0),0);
    TRY(getxattr("base","user.link",&c,1),1);
    REQUIRE(c=='v');
    TRY(symlink("base","sym"),0);
    TRY(syscall(SYS_linkat,AT_FDCWD,"sym",dir,"follow",AT_SYMLINK_FOLLOW),0);
    REQUIRE(same("sub/follow",i,3));
    TRY(unlink("sub/follow"),0);
    int second=openat(dir,"alias",O_RDWR);
    REQUIRE(second>=0);
    TRY(read(second,&c,1),1);
    REQUIRE(c=='x');
    TRY(write(second,"y",1),1);
    TRY(read(fd,&c,1),1);
    REQUIRE(c=='y');
    TRY(unlink("base"),0);
    REQUIRE(same("sub/alias",i,1));
    TRY(syscall(SYS_link,"sub/alias","last"),0);
    TRY(unlink("sub/alias"),0);
    REQUIRE(same("last",i,1));
    TRY(getxattr("last","user.link",&c,1),1);
    REQUIRE(c=='v');
    TRY(unlink("last"),0);
    REQUIRE(!fstat(fd,&st) && st.st_nlink==0);
    puts("ok");
    return 0;
}
'''


class NewLink(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'newlink'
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
                                         '--elf', '/newlink', binary, '--', '/newlink'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_newlink(self):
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
        for segment, before, after, coordinated in (
            ('linkCall', 'nr == 265', 'nr == 264', None),
            ('hardPaths', 'err = flags & 4096', 'err = flags & 2048', None),
            ('hardPaths', 'nsResolve dir2 name 1 2', 'nsResolve dir2 name 1 0', None),
            ('hardMeta', 'kZero meta 64', 'kZero meta 56', None),
            ('HardAdmitted', 'nsInside root dst', 'nsInside root path',
             ('inside root dst', 'inside root path')),
            ('HardAdmitted', 'x != 0x8000 goto unsupported', 'x != 0xa000 goto unsupported',
             ('eq kind (lit 0x8000)', 'eq kind (lit 0xa000)')),
            ('hardAdmit', 'if x == 0xa000 goto supported', 'if x == 0xc000 goto supported', None),
            ('HardAdmitted', 'if x == 0xa000 goto supported', 'if x == 0xc000 goto supported',
             ('eq kind (lit 0xa000) (mutable', 'eq kind (lit 0xc000) (mutable')),
            ('HardAdmitted', 'if x == 0xa000 goto supported', 'if x == 0x1000 goto supported',
             ('eq kind (lit 0xa000) (mutable', 'eq kind (lit 0x1000) (mutable')),
            ('HardAdmitted', 'if x == 0xa000 goto supported', 'if x == 0x8000 goto supported',
             ('eq kind (lit 0xa000) (mutable', 'eq kind (lit 0x8000) (mutable')),
            ('HardAdmitted', 'x <= limit goto readonly', 'x <= node goto readonly',
             ('lt limit ino (read64', 'lt node ino (read64')),
            ('HardPublished', 'store64 binding x 40', 'store64 binding x 48',
             ('store binding (lit 0x28)', 'store binding (lit 0x30)')),
            ('HardPublished', 'store64 meta x 56', 'store64 meta x 48',
             ('store meta (lit 0x38)', 'store meta (lit 0x30)')),
            ('HardPublished', 'binding == 0 goto full', 'binding == 1 goto full',
             ('eq binding z', 'eq binding (lit 0x1)')),
            ('HardPublished', '0xfffffffffffffffe', '0xfffffffffffffffd',
             ('0xfffffffffffffffe', '0xfffffffffffffffd')),
            ('HardPublished', 'watchEvent binding 256', 'watchEvent binding 512',
             ('watch binding (lit 0x100)', 'watch binding (lit 0x200)')),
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
