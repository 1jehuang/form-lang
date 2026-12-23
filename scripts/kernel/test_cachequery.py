"""Native x86-64 resident storage ABI and proof admission controls."""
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
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERROR(x,e) CHECK((x) == -1 && errno == (e))
#define CALL(f,r,s,b) syscall(451, f, r, s, (long)(b))
static char bytes[8193];
int main(int argc, char **argv) {
    int fd = memfd_create("cache",0);
    unsigned long r[2] = {0}, s[6] = {0,1,2,3,4,5};
    CHECK(fd >= 0);
    CHECK(!CALL(fd,r,s,0) && !s[0] && !s[1] && !s[2] && !s[3] && !s[4] && s[5]==5);
    CHECK(write(fd,bytes,sizeof bytes)==sizeof bytes);
    unsigned long cases[][3] = {{0,0,3},{4095,2,2},{4096,4096,1},{8192,0,1},
        {8193,1,1},{12288,0,0},{1UL<<40,1,0},{1,1UL<<40,3}};
    for (int i=0;i<8;i++) {
        CHECK(!CALL(fd,cases[i],s,0));
        CHECK(s[0]==cases[i][2] && !s[1] && !s[2] && !s[3] && !s[4] && s[5]==5);
    }
    s[0]=4095; s[1]=2;
    CHECK(!CALL(fd,s,s,0) && s[0]==2 && !s[1]);
    ERROR(CALL(fd,r,s,1),EINVAL);
    ERROR(CALL(fd,(void *)-8L,s,0),EFAULT);
    ERROR(CALL(fd,r,(void *)-32L,0),EFAULT);
    CHECK(s[0]==2 && lseek(fd,0,SEEK_CUR)==sizeof bytes);
    if (argc>1) {
        r[0]=~0UL; r[1]=2;
        ERROR(CALL(fd,r,s,0),EINVAL);
        CHECK(s[0]==2);
        r[1]=1;
        CHECK(!CALL(fd,r,s,0) && !s[0]);
    }
    CHECK(!close(fd));
    ERROR(CALL(fd,r,s,0),EBADF);
    puts("cache ok");
    return 0;
}
'''


class CacheQuery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'cache'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'cache ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/cache', binary, '--', '/cache', 'guest'],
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
            ('storageCall', 'op == 451', 'op == 452', None),
            ('storageCache', 'bits = load64 desc 24', 'bits = load64 desc 16', None),
            ('storageReport', 'userOk range 16 0', 'userOk range 8 0',
             ('permit range (lit 0x10) z', 'permit range (lit 0x8) z')),
            ('storageReport', 'userOk out 40 1', 'userOk out 40 0',
             ('permit out (lit 0x28) one', 'permit out (lit 0x28) z')),
            ('storageReport', 'room = 0xffffffffffffffff - off', 'room = 0xfffffffffffffffe - off',
             ('sat (lit 0xffffffffffffffff) off', 'sat (lit 0xfffffffffffffffe) off')),
            ('storageReport', 'pages = size + 4095', 'pages = size + 4094',
             ('page (plus size (lit 0xfff))', 'page (plus size (lit 0xffe))')),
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
                    declaration = 'CacheAdmitted'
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
