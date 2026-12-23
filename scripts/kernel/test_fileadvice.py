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
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERROR(x,e) CHECK((x) == -1 && errno == (e))
#define CALL(n,d,a,b,c) syscall(SYS_##n,d,(long)(a),(long)(b),(long)(c))
#define ALLOC(m,o,n) CALL(fallocate,fd,m,o,n)
#define RANGE(o,n,f) CALL(sync_file_range,fd,o,n,f)
int main(int argc, char **argv) {
    int fd = open("data", O_TRUNC|O_RDWR|O_CREAT, 0600);
    int rd = open("data", O_RDONLY), wr = open("data", O_WRONLY);
    CHECK(fd >= 0 && rd >= 0 && wr >= 0 && write(fd,"abcdef",6) == 6);
    CHECK(lseek(fd,2,SEEK_SET) == 2);
    for (int i=0; i<6; ++i) CHECK(CALL(fadvise64,wr,2,0,i) == 0);
    ERROR(CALL(fadvise64,fd,0,0,6),EINVAL);
    ERROR(CALL(fadvise64,fd,-1,1,0),EINVAL);
    ERROR(CALL(fadvise64,fd,0,-1,0),EINVAL);
    CHECK(CALL(readahead,rd,0,4096,0) == 0);
    CHECK(CALL(readahead,rd,1L<<32,0,0) == 0);
    ERROR(CALL(readahead,wr,0,1,0),EBADF);
    ERROR(CALL(readahead,fd,-1,1,0),EINVAL);
    ERROR(CALL(fallocate,rd,0,0,1),EBADF);
    ERROR(ALLOC(0,-1,2),EINVAL);
    ERROR(ALLOC(0,0,0),EINVAL);
    ERROR(ALLOC(0,0,-1),EINVAL);
    ERROR(ALLOC(0,0x7fffffffffffffffL,1),EFBIG);
    ERROR(ALLOC(0x40000000,0,1),EOPNOTSUPP);
    CHECK(ALLOC(0,1,1) == 0 && ALLOC(1,8192,8) == 0);
    char data[8201];
    CHECK(pread(fd,data,sizeof data,0) == 6 && !memcmp(data,"abcdef",6));
    CHECK(ALLOC(0,8192,8) == 0 && ALLOC(0,3,7) == 0);
    CHECK(pread(fd,data,sizeof data,0) == 8200 && !memcmp(data,"abcdef",6));
    for (int i=6; i<8200; ++i) CHECK(!data[i]);
    ERROR(RANGE(0,0,8),EINVAL);
    ERROR(RANGE(-1,0,2),EINVAL);
    ERROR(RANGE(0,-1,2),EINVAL);
    ERROR(RANGE(0x7fffffffffffffffL,1,2),EINVAL);
    CHECK(RANGE(0,0,0) == 0 && RANGE(1,4096,7) == 0);
    ERROR(syscall(SYS_syncfs,-1),EBADF);
    if (argc == 2 && !strcmp(argv[1],"guest")) {
        CHECK(syscall(SYS_syncfs,fd) == 0);
        CHECK(syscall(SYS_sync) == 0);
        ERROR(ALLOC(0,67108864,1),EFBIG);
        ERROR(ALLOC(0,1L<<32,1),EFBIG);
        ERROR(ALLOC(3,0,4),EOPNOTSUPP);
    }
    CHECK(lseek(fd,0,SEEK_CUR) == 2);
    CHECK(close(fd) == 0);
    ERROR(CALL(readahead,fd,0,1,0),EBADF);
    ERROR(CALL(fadvise64,fd,0,1,0),EBADF);
    ERROR(RANGE(0,0,0),EBADF);
    ERROR(ALLOC(0,0,1),EBADF);
    puts("advice ok");
    return 0;
}
'''


class FileAdvice(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'advice'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'advice ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/advice', binary, '--', '/advice', 'guest'],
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
            ('storageCall', 'op == 306 goto advice', 'op == 305 goto advice', None),
            ('storageAdvice', 'flags > 5 goto invalid', 'flags > 6 goto invalid', None),
            ('storageAdvice', 'flags = flags & 2', 'flags = flags & 1', None),
            ('storageAdvice', 'storageExtend node access flags b c', 'storageExtend node access flags c b', None),
            ('storageExtend', 'store64 node old 16', 'store64 node old 24', None),
            ('storageExtend', 'room = 67108864 - off', 'room = 67108865 - off',
             ('let room := sat (lit 0x4000000) off', 'let room := sat (lit 0x4000001) off')),
            ('storageExtend', 'if size <= old goto done', 'if size >= old goto done',
             ('lt old size (memWrite node', 'lt size old (memWrite node')),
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
                    declaration = 'StoragePreservesExtent'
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
