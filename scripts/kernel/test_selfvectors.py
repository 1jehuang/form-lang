"""Native x86-64 same-process vector ABI and proof admission controls."""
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
#include <string.h>
#include <sys/uio.h>
#include <unistd.h>
#define CHECK(expr) do { if (!(expr)) return __LINE__; } while (0)
#define IO(n,l,a,r,b,f) syscall(n, pid, l, (long)(a), r, (long)(b), (long)(f))
#define FAIL(expr,code) CHECK((expr) == -1 && errno == (code))
int main(int argc, char **argv) {
    long pid = getpid();
    char src[] = "abcdefgh", dst[12] = "............";
    struct iovec from[] = {{src, 2}, {(void *)1, 0}, {src+2, 6}};
    struct iovec to[] = {{dst, 3}, {dst+5, 4}};
    CHECK(IO(310,to,2,from,3,0) == 7);
    CHECK(!memcmp(dst, "abc..defg...", 12));
    memset(dst, '.', sizeof dst);
    CHECK(IO(311,from,3,to,2,0) == 7);
    CHECK(!memcmp(dst, "abc..defg...", 12));
    struct iovec bad = {(void *)1, 3};
    for (int n = 310; n <= 311; n++) {
        struct iovec huge = {src, (size_t)-1};
        FAIL(IO(n,&huge,1,to,2,0), EINVAL);
        FAIL(IO(n,to,2,&huge,1,0), EINVAL);
        FAIL(IO(n,to,2,from,3,1), EINVAL);
        FAIL(IO(n,to,1025,from,3,0), EINVAL);
        FAIL(IO(n,to,2,from,1025,0), EINVAL);
        FAIL(IO(n,1L,1,from,3,0), EFAULT);
        FAIL(IO(n,to,2,1L,1,0), EFAULT);
        FAIL(IO(n,&bad,1,from,3,0), EFAULT);
        FAIL(IO(n,to,2,&bad,1,0), EFAULT);
        CHECK(IO(n,0L,0,from,3,0) == 0);
        CHECK(IO(n,to,2,0L,0,0) == 0);
    }
    struct iovec partial[] = {{src,2},bad};
    CHECK(IO(310,to,2,partial,2,0) == 2);
    static char big[9000], out[9000];
    memset(big, 'k', sizeof big);
    struct iovec large = {big, sizeof big}, target = {out, sizeof out};
    long first = IO(311,&large,1,&target,1,0);
    CHECK(first == (argc > 1 ? 8192 : 9000));
    if (first < 9000) {
        CHECK(out[first] == 0);
        large = (struct iovec){big + first, 9000 - first};
        target = (struct iovec){out + first, 9000 - first};
        CHECK(IO(311,&large,1,&target,1,0) == 9000 - first);
    }
    CHECK(!memcmp(big, out, sizeof big));
    char byte = '?';
    struct iovec alias[] = {{0,1},{&byte,1}};
    alias[0].iov_base = &alias[1].iov_base;
    CHECK(IO(311,from,1,alias,2,0) == 2 && byte == 'b');
    return write(1, "self ok\n", 8) != 8;
}
'''


class SelfVectors(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'self'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'self ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/self', binary, '--', '/self', 'guest'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'SelfVectors', 'SelfVectorsFlow', 'SelfVectorsLaw', 'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'SelfVectors.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, declaration, pair in (
            ('call selfAdmission pid me flags a b', 'call selfAdmission pid pid flags a b', 'SelfEntry',
             ('admit (band pid (lit 0xffffffff)) me',
              'admit (band pid (lit 0xffffffff)) (band pid (lit 0xffffffff))')),
            ('pid != me', 'pid != pid', 'SelfConfined', ('eq pid me', 'eq pid pid')),
            ('if flags != 0 goto invalid\nif a > 1024', 'if a != 0 goto invalid\nif a > 1024',
             'SelfConfined', ('eq flags z (lt (lit 0x400)', 'eq a z (lt (lit 0x400)')),
            ('a > 256', 'a > 257', 'SelfConfined',
             ('lt (lit 0x100) a unsupported', 'lt (lit 0x101) a unsupported')),
            ('b > 256', 'b > 257', 'SelfConfined',
             ('lt (lit 0x100) b unsupported', 'lt (lit 0x101) b unsupported')),
            ('if x > room goto cap', 'if y > room goto cap', 'SelfBounded',
             ('(cap y) (cap x)', '(cap y) (lt room y (ret room) (ret x))')),
            ('userOk p n 0', 'userOk p n 1', 'SelfChecked',
             ('permit p n z', 'permit p n one')),
            ('userOk q n 1', 'userOk q n 0', 'SelfChecked',
             ('permit q n one', 'permit q n z')),
            ('flags = a << 4', 'flags = b << 4', 'SelfEntry',
             ('snapshot rows x a', 'snapshot rows x b')),
            ('userOk x flags 0', 'userOk x a 0', 'ArchFlow_storageSelf', None),
            ('userOk y flags 0', 'userOk y b 0', 'ArchFlow_storageSelf', None),
            ('selfTransfer other b rows a', 'selfTransfer rows a other b', 'ArchFlow_storageSelf', None),
            ('n = call selfLimit x y n', 'n = call selfLimit x y x', 'ArchFlow_selfTransfer_step', None),
            ('n = 8192 - total', 'n = 8193 - total', 'SelfProgress',
             ('sat budget total', 'sat (lit 0x2001) total')),
            ('len >= 0x8000000000000000 goto invalid\nif len == 0 goto next',
             'len >= 0x9000000000000000 goto invalid\nif len == 0 goto next',
             'ArchFlow_selfLengths_scan', None),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                source = (HERE / 'SelfVectors.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.cwd / 'SelfVectors.form').write_text(source.replace(before, after))
                plan = (HERE / 'SelfVectorsFlow.form').read_text()
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                    plan = plan.replace(*pair)
                (self.cwd / 'SelfVectorsFlow.form').write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module SelfVectors [0-9a-f]{64}$',
                                         b'module SelfVectors ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
