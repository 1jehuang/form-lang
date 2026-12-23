"""Native Linux and guest user.* ABI comparison, plus repinned proof mutations."""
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
int main(void) {
    const char *a="user.a", *b="user.b";
    char out[4097], data[4096], key[257];
    int fd=open("file", O_CREAT|O_EXCL|O_RDWR, 0600);
    REQUIRE(fd>=0);
    TRY(symlink("file", "sym"), 0);
    TRY(symlinkat("file", AT_FDCWD, "symat"), 0);
    TRY(readlink("symat", out, sizeof out), 4);
    REQUIRE(!memcmp(out,"file",4));
    TRY(listxattr("file", NULL, 0), 0);
    TRY(getxattr("absent", a, NULL, 0), -ENOENT);
    TRY(fgetxattr(-1, a, NULL, 0), -EBADF);
    TRY(getxattr("file", a, NULL, 0), -ENODATA);
    TRY(setxattr("file", a, "x", 1, 4), -EINVAL);
    TRY(setxattr("file", a, "x", 1, 3), -ENODATA);
    TRY(setxattr("file", a, "x", 1, XATTR_REPLACE), -ENODATA);
    TRY(setxattr("file", a, "a\0b", 3, XATTR_CREATE), 0);
    TRY(fsetxattr(fd, a, "x", 1, XATTR_CREATE), -EEXIST);
    TRY(fsetxattr(fd, a, "x", 1, 3), -EEXIST);
    TRY(getxattr("sym", a, NULL, 0), 3);
    TRY(lgetxattr("sym", a, NULL, 0), -ENODATA);
    TRY(llistxattr("sym", out, sizeof out), 0);
    TRY(lsetxattr("sym", a, "", 0, 0), -EPERM);
    TRY(lremovexattr("sym", a), -EPERM);
    TRY(syscall(SYS_fsetxattr, fd, a, 1UL, 3UL, 0), -EFAULT);
    TRY(syscall(SYS_fgetxattr, fd, a, 1UL, 3UL), -EFAULT);
    TRY(syscall(SYS_fgetxattr, fd, 1UL, out, 3UL), -EFAULT);
    TRY(syscall(SYS_flistxattr, fd, 1UL, 7UL), -EFAULT);
    TRY(syscall(SYS_fsetxattr, fd, a, data, 65537UL, 0), -E2BIG);
    memset(out, '!', sizeof out);
    TRY(fgetxattr(fd, a, out, 2), -ERANGE);
    REQUIRE(out[0]=='!');
    TRY(lgetxattr("file", a, out, 3), 3);
    REQUIRE(!memcmp(out,"a\0b!",4));
    TRY(fsetxattr(fd, a, "y", 1, XATTR_REPLACE), 0);
    TRY(lsetxattr("file", b, NULL, 0, 0), 0);
    TRY(fgetxattr(fd, b, out, sizeof out), 0);
    TRY(flistxattr(fd, NULL, 0), 14);
    TRY(listxattr("sym", out, 13), -ERANGE);
    TRY(llistxattr("file", out, 14), 14);
    REQUIRE((!memcmp(out,a,7) && !memcmp(out+7,b,7)) || (!memcmp(out,b,7) && !memcmp(out+7,a,7)));
    TRY(getxattr("sym", a, out, 1), 1);
    REQUIRE(out[0]=='y');
    TRY(removexattr("sym", a), 0);
    TRY(lremovexattr("file", a), -ENODATA);
    TRY(fsetxattr(fd, b, "z", 1, XATTR_CREATE), -EEXIST);
    TRY(fsetxattr(fd, b, "z", 1, XATTR_REPLACE), 0);
    TRY(flistxattr(fd, out, 7), 7);
    REQUIRE(!memcmp(out,b,7));
    TRY(rename("file", "moved"), 0);
    TRY(getxattr("moved", b, out, sizeof out), 1);
    REQUIRE(out[0]=='z');
    TRY(unlink("moved"), 0);
    int fresh=open("moved", O_CREAT|O_RDWR, 0600);
    REQUIRE(fresh>=0);
    TRY(fgetxattr(fresh,b,NULL,0), -ENODATA);
    TRY(fgetxattr(fd,b,NULL,0), 1);
    TRY(fremovexattr(fd,b), 0);
    TRY(flistxattr(fd,NULL,0), 0);
    TRY(fgetxattr(fresh,"",NULL,0), -ERANGE);
    TRY(fgetxattr(fresh,"user.",NULL,0), -EINVAL);
    TRY(fgetxattr(fresh,"bogus.x",NULL,0), -EOPNOTSUPP);
    memset(key, 'k', 256); memcpy(key,"user.",5); key[256]=0;
    TRY(fsetxattr(fresh,key,"",0,0), -ERANGE);
    key[255]=0;
    TRY(fsetxattr(fresh,key,"",0,0), 0);
    TRY(flistxattr(fresh,out,256), 256);
    REQUIRE(!memcmp(key,out,256));
    TRY(lremovexattr("moved",key), 0);
    memset(data,0xab,sizeof data);
    TRY(fsetxattr(fresh,a,data,sizeof data,0), 0);
    TRY(getxattr("moved",a,out,sizeof data), 4096);
    REQUIRE(!memcmp(data,out,sizeof data));
    TRY(mkdir("dir",0700), 0);
    TRY(setxattr("dir",a,"dir",3,0), 0);
    TRY(getxattr("dir",a,out,sizeof out), 3);
    REQUIRE(!memcmp(out,"dir",3));
    // Fill the remaining six rows. Do not assume an enumeration order.
    char tag[]="user.0";
    for(int i=0;i<6;i++) {
        tag[5]='0'+i;
        TRY(setxattr("dir",tag,tag,6,XATTR_CREATE),0);
    }
    TRY(listxattr("dir",NULL,0),49);
    TRY(getxattr("dir",tag,out,6),6);
    REQUIRE(!memcmp(out,tag,6));
    TRY(setxattr("dir",tag,"last",4,XATTR_REPLACE),0);
    TRY(removexattr("dir",a),0);
    TRY(setxattr("dir",tag,"bad",3,XATTR_CREATE),-EEXIST);
    TRY(getxattr("dir",tag,out,4),4);
    REQUIRE(!memcmp(out,"last",4));
    TRY(setxattr("dir",a,"new",3,XATTR_CREATE),0);
    TRY(listxattr("dir",NULL,0),49);
    puts("ok");
    return 0;
}
'''


class UserAttrs(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'userattrs'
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
                                         '--elf', '/userattrs', binary, '--', '/userattrs'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_userattrs(self):
        for name in ('Architecture', 'Links', 'LinksFlow', 'UserAttrsFlow', 'UserAttrsLaw',
                     'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'Links.form'
        flow = self.cwd / 'UserAttrsFlow.form'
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
            ('linkCall', 'nr > 199', 'nr > 198', None),
            ('xaCall', 'how == 1', 'how == 0', None),
            ('xaCall', 'kind != 0', 'kind != 1', None),
            ('xaApply', 'flags > 3', 'flags > 4', None),
            ('xaApply', 'id <= limit', 'id < limit', None),
            ('xaApply', 'bits & 128', 'bits & 256', None),
            ('xaName', 'userText src buf 256', 'userText src buf 257', None),
            ('xaList_scan', 'len = load64 p 16', 'len = load64 p 8', None),
            ('xaFind_scan', 'owner != node goto next\nq', 'owner == node goto next\nq', None),
            ('xaInstall', 'store64 row size 8', 'store64 row size 16', None),
            ('xaInstall', 'owner = flags & 1', 'owner = flags & 2', None),
            ('xaOut', 'cap < n', 'cap <= n', None),
            ('xaPut', 'size > 4096', 'size > 4097', None),
            ('XaVisible', 'kCopy dst src n', 'kCopy dst src cap',
             ('copy dst src n', 'copy dst src cap')),
            ('XaVisible', 'userOk dst n 1', 'userOk dst n 0',
             ('check dst n (lit 0x1)', 'check dst n z')),
            ('XaAdmitted', 'size > 4096', 'size > 4097',
             ('lt (lit 0x1000) size', 'lt (lit 0x1001) size')),
            ('XaAdmitted', 'userOk src size 0', 'userOk src size 1',
             ('check src size z', 'check src size (lit 0x1)')),
        ):
            with self.subTest(segment=segment, mutation=after):
                profile.write_bytes(pinned)
                self.assertEqual(code.count(before), 1)
                source.write_text(code.replace(before, after))
                if coordinated:
                    self.assertEqual(plan.count(coordinated[0]), 1)
                flow.write_text(plan.replace(*coordinated) if coordinated else plan)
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
