"""Native Linux and guest linkat AT_EMPTY_PATH ABI comparison, plus repinned proof mutations."""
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
    int path=open("base",O_PATH|O_CLOEXEC);
    REQUIRE(path>=0);
    #define LINK(f,p,d,a) syscall(SYS_linkat,f,p,AT_FDCWD,d,a)
    TRY(LINK(fd,"","ordinary",AT_EMPTY_PATH),0);
    REQUIRE(same("ordinary",i,2));
    TRY(LINK(path,"","ordinary",AT_EMPTY_PATH),-EEXIST);
    TRY(rename("base","moved"),0);
    REQUIRE(open("base",O_CREAT|O_EXCL|O_RDWR,0600)>=0);
    TRY(LINK(path,"","handle",AT_EMPTY_PATH|AT_SYMLINK_FOLLOW),0);
    REQUIRE(same("handle",i,3));
    TRY(symlink("moved","sym"),0);
    TRY(LINK(AT_FDCWD,"sym","follow",AT_EMPTY_PATH|AT_SYMLINK_FOLLOW),0);
    REQUIRE(same("follow",i,4));
    TRY(LINK(AT_FDCWD,"moved","named",AT_EMPTY_PATH),0);
    REQUIRE(same("named",i,5));
    TRY(LINK(fd,"","bad",0),-ENOENT);
    TRY(LINK(fd,"","bad",AT_EMPTY_PATH|2),-EINVAL);
    TRY(LINK(fd,(void*)1,"bad",AT_EMPTY_PATH),-EFAULT);
    TRY(LINK(-1,"","bad",AT_EMPTY_PATH),-EBADF);
    TRY(LINK(AT_FDCWD,"","bad",AT_EMPTY_PATH),-EPERM);
    TRY(unlink("ordinary"),0);
    TRY(unlink("handle"),0);
    TRY(unlink("follow"),0);
    TRY(unlink("named"),0);
    TRY(unlink("moved"),0);
    TRY(rename("base","moved"),0);
    TRY(LINK(path,"","bad",AT_EMPTY_PATH),-ENOENT);
    TRY(LINK(fd,"","bad",AT_EMPTY_PATH),-ENOENT);
    TRY(close(path),0);
    TRY(LINK(path,"","bad",AT_EMPTY_PATH),-EBADF);
    TRY(stat("bad",&st),-ENOENT);
    puts("ok");
    return 0;
}
'''


class LinkHandles(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'linkhandles'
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
                                         '--elf', '/linkhandles', binary, '--', '/linkhandles'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_linkhandles(self):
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
            ('HardProbeSafe', 'userOk src 1 0', 'userOk src 0 0',
             ('ok name (lit 0x1) z', 'ok name z z')),
            ('HardProbeSafe', 'err = load8 src', 'err = load8 src 1',
             ('read8 name z', 'read8 name (lit 0x1)')),
            ('HardProbeSafe', 'err = flags & 4096', 'err = flags & 2048',
             ('band flags (lit 0x1000)) z named', 'band flags (lit 0x800)) z named')),
            ('HardProbeSafe', 'err = flags & 0xffffe3ff', 'err = flags & 0xffffe3fe',
             ('band flags (lit 0xffffe3ff)', 'band flags (lit 0xffffe3fe)')),
            ('hardPaths', 'memPublish dir dir2 name', 'memPublish dir2 dir name', None),
            ('HardRouted', 'memPublish dir dir2 name', 'memPublish dir2 dir name',
             ('publish dir (band fd mask) dst', 'publish (band fd mask) dir dst')),
            ('HardRouted', 'memPublish dir dir2 name', 'memPublish dir dir2 src',
             ('publish dir (band fd mask) dst', 'publish dir (band fd mask) name')),
            ('HardRouted', 'memPublish dir dir2 name\nreturn err', 'memPublish dir dir2 name\nreturn 0',
             ('dst (fun (rc : V) => ret rc)', 'dst (fun (rc : V) => ret z)')),
            ('HardRouted', 'cross:\nerr = 0 -% 18', 'cross:\nerr = 0 -% 9',
             ('eq p (lit 0x2) (fail (lit 0x12))', 'eq p (lit 0x2) (fail (lit 0x9))')),
            ('hardPaths', 'userOk src 1 0', 'userOk src 0 0', None),
            ('hardPaths', 'err = load8 src', 'err = load8 src 1', None),
            ('hardPaths', 'path = call hardHandle dir', 'path = call hardHandle dir2', None),
            ('HardHandleSafe', 'if desc == 0 goto badfd', 'if desc == 1 goto badfd',
             ('eq d z (ret (lit 0x1))', 'eq d (lit 0x1) (ret (lit 0x1))')),
            ('HardHandleSafe', 'x = load64 desc 24', 'x = load64 desc 16',
             ('read64 d (lit 0x18) (fun (k : V)', 'read64 d (lit 0x10) (fun (k : V)')),
            ('HardHandleSafe', 'if node == 0 goto foreign', 'if node == 1 goto foreign',
             ('eq n z foreign', 'eq n (lit 0x1) foreign')),
            ('HardHandleSafe', 'path = load64 node\nif path == 0 goto missing', 'path = load64 node\nif path == 1 goto missing',
             ('eq p z (ret z)', 'eq p (lit 0x1) (ret z)')),
            ('HardHandleSafe', 'if x != node goto missing', 'if x != desc goto missing',
             ('eq b n (ret p)', 'eq b d (ret p)')),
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
