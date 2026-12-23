"""Native x86-64 six-register vector ABI and proof admission controls."""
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
#include <sys/syscall.h>
#include <sys/uio.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERROR(x,e) CHECK((x) == -1 && errno == (e))
#define IO(n,v,c,o,f) syscall(n, fd, v, (long)(c), (long)(o), 123L, (long)(f))
#define POS(x) CHECK(lseek(alias, 0, SEEK_CUR) == (x))
int main(void) {
    int fd = open("data", O_TRUNC|O_RDWR|O_CREAT, 0600), alias = dup(fd);
    CHECK(fd >= 0 && alias >= 0 && write(fd,"abcdefgh",8) == 8);
    CHECK(lseek(alias, 2, SEEK_SET) == 2);
    char buf[32] = {0};
    struct iovec in[] = {{buf,2},{NULL,0},{buf+2,3}};
    struct iovec out[] = {{"XY",2},{"Z",1}};
    CHECK(IO(SYS_preadv,in,3,5,-1) == 3 && !memcmp(buf,"fgh",3));
    POS(2);
    CHECK(IO(SYS_pwritev,out,2,1,-1) == 3);
    POS(2);
    CHECK(IO(SYS_preadv2,in,3,-1,0) == 5 && !memcmp(buf,"YZefg",5));
    POS(7);
    CHECK(IO(SYS_pwritev2,out,2,-1,0) == 3);
    POS(10);
    CHECK(IO(SYS_preadv2,in,3,0,0) == 5 && !memcmp(buf,"aXYZe",5));
    CHECK(IO(SYS_preadv,in,3,1L<<32,0) == 0);
    CHECK(IO(SYS_pwritev2,out,2,0,16) == 3);
    POS(10);
    CHECK(!(fcntl(alias,F_GETFL) & O_APPEND));
    CHECK(IO(SYS_pwritev2,out,2,-1,16) == 3);
    POS(16);
    CHECK(lseek(alias, 1, SEEK_SET) == 1);
    CHECK(fcntl(alias,F_SETFL,O_APPEND) == 0);
    CHECK(IO(SYS_pwritev,out,2,0,0) == 3);
    POS(1);
    CHECK(fcntl(alias,F_SETFL,0) == 0);
    ERROR(IO(SYS_preadv,in,3,-1,0),EINVAL);
    ERROR(IO(SYS_pwritev2,out,2,-2,0),EINVAL);
    ERROR(IO(SYS_preadv2,in,3,0,0x40000000),EOPNOTSUPP);
    ERROR(IO(SYS_pwritev2,(void*)1,2,5,16),EFAULT);
    CHECK(!(fcntl(alias,F_GETFL) & O_APPEND));
    ERROR(IO(SYS_preadv,in,1025,0,0),EINVAL);
    CHECK(IO(SYS_preadv,NULL,0,1,0) == 0);
    struct iovec bad[] = {{"!",1},{buf,(size_t)-1}};
    ERROR(IO(SYS_pwritev,bad,2,0,0),EINVAL);
    bad[0].iov_base = (void*)1;
    ERROR(IO(SYS_preadv,bad,1,0,0),EFAULT);
    POS(1);
    struct iovec self[2] = {{&self[1],16},{buf,3}};
    CHECK(IO(SYS_preadv,self,2,0,0) == 19 && !memcmp(buf,"XYZ",3));
    POS(1);
    CHECK(pread(alias,buf,sizeof buf,0) == 19);
    CHECK(!memcmp(buf,"aXYZefgXYZXYZXYZXYZ",19));
    CHECK(close(fd) == 0);
    ERROR(IO(SYS_preadv,in,3,0,0),EBADF);
    puts(buf);
    return 0;
}
'''


class FileVectors(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'vectors'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'aXYZefgXYZXYZXYZXYZ\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/vectors', binary, '--', '/vectors'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'Storage', 'StorageFlow', 'StorageLaw', 'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Storage.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, before, after, pair in (
            ('storageCall', 'op == 295', 'op == 294', None),
            ('storageVectors', 'pos = load64 frame Frame_r10', 'pos = load64 frame Frame_r8', None),
            ('storageVectors', 'store64 desc saved 8', 'store64 desc pos 8', None),
            ('storageVectors', 'store64 desc old 16', 'store64 desc tmp 16', None),
            ('storageGuard', 'flags != 16', 'flags != 32',
             ('eq flags (lit 0x10)', 'eq flags (lit 0x20)')),
            ('storageGuard', 'op < 327', 'op < 328',
             ('lt op (lit 0x147)', 'lt op (lit 0x148)')),
            ('storageGuard', 'pos == 0xffffffffffffffff goto options',
             'pos == 0xfffffffffffffffe goto options',
             ('eq pos (lit 0xffffffffffffffff) options', 'eq pos (lit 0xfffffffffffffffe) options')),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                source = (HERE / 'Storage.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.cwd / 'Storage.form').write_text(source.replace(before, after))
                plan = (HERE / 'StorageFlow.form').read_text()
                declaration = 'ArchFlow_' + segment
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                    plan = plan.replace(*pair)
                    declaration = 'StorageAdmitted'
                (self.cwd / 'StorageFlow.form').write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Storage [0-9a-f]{64}$',
                                         b'module Storage ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
