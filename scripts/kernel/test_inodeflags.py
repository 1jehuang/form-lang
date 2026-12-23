"""Native Linux and guest NODUMP comparison and repinned proof mutations."""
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
#include <sys/ioctl.h>
#include <linux/fs.h>
int main(void) {
    enum { GET=468, SET=469 };
    struct { unsigned long flags, hints, policy, extra; } a = {0};
    int dir=open(".",O_RDONLY|O_DIRECTORY);
    REQUIRE(dir>=0);
    int fd=openat(dir,"file",O_CREAT|O_EXCL|O_RDWR,0600);
    REQUIRE(fd>=0);
#define ATTR(n,p,len) syscall(n,dir,"file",p,(unsigned long)(len),0)
    TRY(ATTR(GET,&a,23),-EINVAL);
    TRY(ATTR(SET,&a,4097),-E2BIG);
    TRY(syscall(GET,dir,"file",&a,24UL,1),-EINVAL);
    TRY(ATTR(GET,1UL,24),-EFAULT);
    TRY(ATTR(SET,1UL,24),-EFAULT);
    TRY(syscall(GET,-1,"",&a,24UL,AT_EMPTY_PATH),-EBADF);
    TRY(syscall(GET,dir,"absent",&a,24UL,0),-ENOENT);
    a.extra=1;
    TRY(ATTR(SET,&a,sizeof a),-E2BIG);
    TRY(ATTR(GET,&a,sizeof a),0);
    REQUIRE(!a.extra);
    unsigned long base=a.flags;
    a.flags ^= FS_XFLAG_NODUMP;
    TRY(ATTR(SET,&a,sizeof a),0);
    TRY(link("file","alias"),0);
    TRY(syscall(GET,dir,"alias",&a,24UL,0),0);
    REQUIRE((a.flags ^ base) & FS_XFLAG_NODUMP);
    unsigned int flags[2]={0,0x12345678};
    TRY(ioctl(fd,FS_IOC_GETFLAGS,flags),0);
    REQUIRE(flags[1]==0x12345678);
    REQUIRE(!!(flags[0]&FS_NODUMP_FL)==!!(a.flags&FS_XFLAG_NODUMP));
    flags[0]^=FS_NODUMP_FL;
    TRY(ioctl(fd,FS_IOC_SETFLAGS,flags),0);
    TRY(syscall(GET,fd,NULL,&a,24UL,AT_EMPTY_PATH),0);
    REQUIRE(!((a.flags ^ base) & FS_XFLAG_NODUMP));
    puts("ok");
    return 0;
}
'''


class InodeFlags(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'inodeflags'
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
                                         '--elf', '/inodeflags', binary, '--', '/inodeflags'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_inodeflags(self):
        for name in ('Architecture', 'FileFlags', 'FileFlagsFlow', 'FileFlagsLaw',
                     'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'FileFlags.form'
        flow = self.cwd / 'FileFlagsFlow.form'
        pinned, code, plan = profile.read_bytes(), source.read_text(), flow.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'FileFlags.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, before, after, coordinated in (
            ('attrNode', 'index > 65536', 'index > 65537', None),
('attrNode', 'userOk buf size 1', 'userOk buf size 0', None),
            ('AttrFields', 'x == 128', 'x == 129',
             ('eq x (lit 0x80)', 'eq x (lit 0x81)')),
            ('AttrChecked', 'userOk buf size 0', 'userOk buf 4 0',
             ('probe buf size z', 'probe buf (lit 0x4) z')),
('attrInput', 'userOk buf size 0', 'userOk buf 4 0', None),
            ('AttrAdmission', 'size > 4096', 'size > 4097',
             ('lt (lit 0x1000) size', 'lt (lit 0x1001) size')),
            ('AttrAdmission', 'size < 24', 'size < 23',
             ('lt size (lit 0x18)', 'lt size (lit 0x17)')),
            ('AttrAdmission', 'flags & 0xffffeeff', 'flags & 0xffffeefe',
             ('band flags (lit 0xffffeeff)', 'band flags (lit 0xffffeefe)')),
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
                updated, count = re.subn(rb'(?m)^module FileFlags [0-9a-f]{64}$',
                                         b'module FileFlags ' + digest[1], pinned)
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
