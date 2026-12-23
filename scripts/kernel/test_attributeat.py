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
    enum { SET=463, GET=464, LIST=465, REMOVE=466 };
    char out[16], data[]="a\0b";
    const char *key="user.a";
    struct { void *value; unsigned size, flags; unsigned long extra; } a={data,3,XATTR_CREATE,0};
    TRY(mkdir("sub",0700),0);
    int dir=open("sub",O_DIRECTORY|O_RDONLY);
    REQUIRE(dir>=0);
    int fd=openat(dir,"file",O_CREAT|O_EXCL|O_RDWR,0600);
    REQUIRE(fd>=0);
    TRY(symlinkat("file",dir,"sym"),0);
#define AT(n,flags,len) syscall(n,dir,"file",flags,key,&a,(unsigned long)(len))
    TRY(AT(SET,0,15),-EINVAL);
    TRY(AT(SET,0,4097),-E2BIG);
    TRY(syscall(SET,dir,"file",0,key,1UL,16UL),-EFAULT);
    a.extra=1;
    TRY(AT(SET,0,sizeof a),-E2BIG);
    a.extra=0;
    TRY(AT(SET,2,16),-EINVAL);
    a.flags=4;
    TRY(AT(SET,0,16),-EINVAL);
    a.flags=XATTR_CREATE;
    TRY(AT(SET,0,sizeof a),0);
    TRY(syscall(SET,fd,"",AT_EMPTY_PATH,key,&a,16UL),-EEXIST);
    TRY(fgetxattr(fd,key,NULL,0),3);
    TRY(AT(GET,0,16),-EINVAL);
    a.flags=0;
    a.size=0;
    a.value=NULL;
    TRY(AT(GET,0,16),3);
    TRY(syscall(GET,dir,"sym",0,key,&a,16UL),3);
    TRY(syscall(GET,dir,"sym",AT_SYMLINK_NOFOLLOW,key,&a,16UL),-ENODATA);
    TRY(AT(GET,AT_SYMLINK_FOLLOW,16),-EINVAL);
    TRY(syscall(GET,dir,"file",0,key,1UL,16UL),-EFAULT);
    TRY(syscall(GET,fd,"",0,key,&a,16UL),-ENOENT);
    TRY(syscall(GET,-1,"",AT_EMPTY_PATH,key,&a,16UL),-EBADF);
    TRY(syscall(GET,fd,NULL,AT_EMPTY_PATH,key,&a,16UL),3);
    TRY(syscall(GET,fd,1UL,AT_EMPTY_PATH,key,&a,16UL),-EFAULT);
    TRY(syscall(GET,dir,"absent",0,key,&a,16UL),-ENOENT);
    a.value=out;
    memset(out,'!',sizeof out);
    a.size=2;
    TRY(AT(GET,0,16),-ERANGE);
    REQUIRE(out[0]=='!');
    a.size=3;
    TRY(syscall(GET,fd,"",AT_EMPTY_PATH,key,&a,sizeof a),3);
    REQUIRE(!memcmp(out,data,3) && out[3]=='!');
    a.value=(void*)1;
    TRY(AT(GET,0,16),-EFAULT);
    TRY(AT(SET,0,16),-EFAULT);
    TRY(syscall(LIST,dir,"file",2,NULL,0UL),-EINVAL);
    TRY(syscall(LIST,dir,"file",0,NULL,0UL),7);
    TRY(syscall(LIST,dir,"file",0,out,6UL),-ERANGE);
    TRY(syscall(LIST,dir,"file",0,1UL,7UL),-EFAULT);
    TRY(syscall(LIST,fd,"",AT_EMPTY_PATH,out,7UL),7);
    REQUIRE(!memcmp(out,key,7) && out[7]=='!');
    TRY(syscall(REMOVE,dir,"file",2,key),-EINVAL);
    TRY(syscall(REMOVE,dir,"file",0,key),0);
    TRY(fgetxattr(fd,key,NULL,0),-ENODATA);
    TRY(fsetxattr(fd,key,data,3,0),0);
    TRY(syscall(REMOVE,fd,"",AT_EMPTY_PATH,key),0);
    TRY(syscall(LIST,dir,"file",0,NULL,0UL),0);
    puts("ok");
    return 0;
}
'''


class AttributeAt(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'attributeat'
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
                                         '--elf', '/attributeat', binary, '--', '/attributeat'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_attributeat(self):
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
            ('linkCall', 'nr > 466', 'nr > 465', None),
            ('xaAt', 'flags & 0xffffeeff', 'flags & 0xffffeefe', None),
            ('xaAt', 'userOk path 1 0', 'userOk path 0 0', None),
            ('xaAt', 'tmp + 190', 'tmp + 189', None),
            ('xaDecode', 'load32 arg 12', 'load32 arg 8', None),
            ('xaDecode', 'options != 0', 'options != 1', None),
            ('XaEnvelopeChecked', 'len > 4096', 'len > 4097',
             ('lt (lit 0x1000) len', 'lt (lit 0x1001) len')),
            ('XaEnvelopeChecked', 'len < 16', 'len < 15',
             ('lt len header', 'lt len (lit 0xf)')),
            ('XaEnvelopeChecked', 'userOk arg len 0', 'userOk arg 16 0',
             ('probe arg len z', 'probe arg header z')),
            ('XaTailChecked', 'byte != 0', 'byte != 1',
             ('eq b z\n    (scan', 'eq b (lit 0x1)\n    (scan')),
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
