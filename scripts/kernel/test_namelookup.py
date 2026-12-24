"""Compare private name handles, never open a host handle."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define FAIL(x,e) CHECK((x) == -1 && errno == (e))
struct handle { unsigned size; int type; unsigned char data[129]; };
static int same(struct handle *a, struct handle *b) {
    return a->size == b->size && a->type == b->type && !memcmp(a->data,b->data,a->size);
}
#define NAME(d,p,h,m,f) syscall(SYS_name_to_handle_at,d,p,h,m,f)
int main(void) {
    struct handle a,b;
    int m=-1, other=-1;
    int fd=open("item", O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(fd>=0);
    int dir=open(".", O_PATH|O_DIRECTORY);
    CHECK(dir>=0);
    memset(&a,0xa5,sizeof(a)); a.size=0;
    long rc=NAME(dir,"item",&a,&m,0);
#ifndef FORM_GUEST
    if (rc==-1 && (errno==EOPNOTSUPP || errno==ENOSYS || errno==EPERM)) return 201;
#endif
    CHECK(rc==-1 && errno==EOVERFLOW && m>0 && a.size>0 && a.size<=128);
    unsigned need=a.size;
    for (int i=0;i<129;i++) CHECK(a.data[i]==0xa5);
    a.size=need-1;
    FAIL(NAME(dir,"item",&a,&other,0),EOVERFLOW);
    CHECK(a.size==need && other==m && a.data[0]==0xa5);
    CHECK(!NAME(dir,"item",&a,&other,0) && a.size==need && other==m && a.data[need]==0xa5);
    CHECK(!link("item","second"));
    b.size=128;
    CHECK(!NAME(AT_FDCWD,"second",&b,&other,0) && other==m && same(&a,&b));
    b.size=128;
    CHECK(!NAME(fd,"",&b,&other,AT_EMPTY_PATH) && same(&a,&b));
    CHECK(!symlink("item","sym"));
    b.size=128;
    CHECK(!NAME(dir,"sym",&b,&other,AT_SYMLINK_FOLLOW) && same(&a,&b));
    b.size=128;
    CHECK(!NAME(dir,".",&b,&other,0) && other==m && !same(&a,&b));
    b.size=129;
    FAIL(NAME(dir,"item",&b,&other,0),EINVAL);
    FAIL(NAME(dir,"absent",&b,&other,0),ENOENT);
    FAIL(NAME(fd,"",&b,&other,0),ENOENT);
    FAIL(NAME(-1,"",&b,&other,AT_EMPTY_PATH),EBADF);
    FAIL(NAME(fd,"item",&b,&other,0),ENOTDIR);
    FAIL(NAME(dir,"item",&b,&other,0x100),EINVAL);
    FAIL(NAME(dir,(void*)1,&b,&other,0),EFAULT);
    FAIL(NAME(dir,"item",(void*)1,&other,0),EFAULT);
    b.size=128;
    FAIL(NAME(dir,"item",&b,(void*)1,0),EFAULT);
    char bad[4096]; memset(bad,'a',sizeof(bad));
    FAIL(NAME(dir,bad,&b,&other,0),ENAMETOOLONG);
#ifdef FORM_GUEST
    struct stat st;
    CHECK(!syscall(SYS_fstat,fd,&st) && m==1 && need==8 && a.type==126);
    CHECK(!memcmp(a.data,&st.st_ino,8));
    FAIL(NAME(dir,"sym",&b,&other,0),EOPNOTSUPP);
    FAIL(syscall(SYS_open_by_handle_at,dir,&a,O_RDONLY),EPERM);
    FAIL(syscall(SYS_open_by_handle_at,AT_FDCWD,&a,O_DIRECTORY),EPERM);
    FAIL(syscall(SYS_open_by_handle_at,-1,&a,O_RDONLY),EBADF);
    FAIL(syscall(SYS_open_by_handle_at,dir,(void*)1,O_RDONLY),EFAULT);
    b.size=0;
    FAIL(syscall(SYS_open_by_handle_at,dir,&b,O_RDONLY),EINVAL);
    b.size=8; b.type=0x40000;
    FAIL(syscall(SYS_open_by_handle_at,dir,&b,O_RDONLY),EINVAL);
#endif
    CHECK(!close(dir) && !close(fd));
    puts("handle identity ok");
    return 0;
}
'''


class NameLookup(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def build(self, guest=False):
        binary = self.root / ('guest' if guest else 'native')
        opts = ['-DFORM_GUEST'] if guest else []
        subprocess.run(['cc', '-O2', *opts, '-x', 'c', '-', '-o', binary], cwd=self.root,
                       input=PROBE.encode(), timeout=30, check=True)
        return binary

    def test_linux_reference(self):
        result = subprocess.run([self.build()], cwd=self.root, timeout=30, capture_output=True)
        if result.returncode == 201:
            self.skipTest('scratch filesystem or host policy does not support handles')
        self.assertEqual((result.returncode, result.stdout), (0, b'handle identity ok\n'), result)

    def test_guest(self):
        result = subprocess.run([KERNEL, '--tcg', '--report', '--memory', '256',
                                 '--elf', '/probe', self.build(True), '--', '/probe'],
                                cwd=self.root, capture_output=True, timeout=45)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\nhandle identity ok\n\nForm Kernel: exit 0x0 \n'), result)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.root / source.name)
        profile = self.root / 'Architecture.form'
        body = self.root / 'FileHandle.form'
        flow = self.root / 'FileHandleFlow.form'
        frame = self.root / 'frame'
        pinned, code, plan = (p.read_bytes() for p in (profile, body, flow))

        def check():
            return subprocess.run([FORM, '--proof-frame', body.name, frame], cwd=self.root,
                                  capture_output=True, timeout=600)

        ok = check()
        self.assertEqual(ok.returncode, 0, ok.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        # First change only the system body. Then change both it and its
        # independent CPS specification, so only the safety law catches it.
        cases = [
            ('ArchFlow_fileHandleCall', b't == 304', b't == 303', None, None),
            ('ArchFlow_fhText_scan', b'userOk p 1 0', b'userOk p 2 0', None, None),
            ('HandleDenied', b'identityEmpty 4', b'identityEmpty 2',
             b'caps (lit 0x4)', b'caps (lit 0x2)'),
            ('HandleCapacity', b'userOk h 16 1', b'userOk h 8 1',
             b'checked h (lit 0x10)', b'checked h (lit 0x8)'),
            ('HandleOrigin', b't = flags & 4096', b't = flags & 1024',
             b'band flags (lit 0x1000)', b'band flags (lit 0x400)'),
            ('HandlePublic', b't = load64 node 40', b't = load64 node 8',
             b'read64 node (lit 0x28)', b'read64 node (lit 0x8)'),
        ]
        for name, a, b, x, y in cases:
            with self.subTest(name=name):
                self.assertIn(a, code)
                body.write_bytes(code.replace(a, b))
                if x:
                    self.assertEqual(plan.count(x), 1)
                flow.write_bytes(plan.replace(x, y) if x else plan)
                profile.write_bytes(pinned)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module FileHandle [0-9a-f]{64}$',
                                         b'module FileHandle ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {name} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
