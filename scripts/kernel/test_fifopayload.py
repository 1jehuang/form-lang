"""Linux transfer oracle, guest comparison and repinned proof failures."""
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
#include <sys/uio.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
int main(void) {
    int nb = SPLICE_F_NONBLOCK;
    CHECK(!syscall(SYS_mknodat, AT_FDCWD, "fifo", S_IFIFO|0600, 0));
    CHECK(!syscall(SYS_mknodat, AT_FDCWD, "other", S_IFIFO|0600, 0));
    int r = open("fifo", O_RDONLY|O_NONBLOCK);
    int w = open("fifo", O_WRONLY|O_NONBLOCK);
    int rw = open("fifo", O_RDWR|O_NONBLOCK);
    int out = open("other", O_RDWR|O_NONBLOCK);
    CHECK(r >= 0 && w >= 0 && rw >= 0 && out >= 0);
    char buf[8] = {0};
    ERR(read(w, buf, 1), EBADF);
    ERR(write(r, "x", 1), EBADF);
    ERR(read(r, buf, 1), EAGAIN);
    CHECK(write(w, "abc", 3) == 3);
    ERR(tee(r, w, 1, nb), EINVAL);
    ERR(splice(r, NULL, rw, NULL, 1, nb), EINVAL);
    ERR(splice(w, NULL, out, NULL, 1, nb), EBADF);
    ERR(tee(out, r, 1, nb), EBADF);
    CHECK(tee(rw, out, 3, nb) == 3);
    CHECK(read(out, buf, 3) == 3 && !memcmp(buf, "abc", 3));
    CHECK(splice(r, NULL, out, NULL, 3, nb) == 3);
    CHECK(read(out, buf, 3) == 3 && !memcmp(buf, "abc", 3));
    ERR(read(rw, buf, 1), EAGAIN);
    CHECK(write(rw, "z", 1) == 1 && read(rw, buf, 1) == 1 && buf[0] == 'z');
    struct iovec v = { "xyz", 3 }, u = { buf, 3 };
    CHECK(vmsplice(rw, &v, 1, nb) == 3);
    CHECK(vmsplice(r, &u, 1, nb) == 3 && !memcmp(buf, "xyz", 3));
    CHECK(!close(w));
    ERR(read(r, buf, 1), EAGAIN);
    CHECK(!close(rw) && !read(r, buf, 1));
    puts("fifo payload ok");
    return 0;
}
'''


class FifoPayload(unittest.TestCase):
    def reference(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=15)
        self.assertEqual((native.returncode, native.stdout), (0, b'fifo payload ok\n'))
        return binary, native.stdout

    def test_native(self):
        self.reference()

    def test_guest(self):
        binary, oracle = self.reference()
        result = subprocess.run([KERNEL, '--tcg', '--report', '--memory', '256',
                                 '--elf', '/probe', binary, '--', '/probe'],
                                cwd=binary.parent, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=45)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n' + oracle +
                          b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Pipe', 'PipeFlow', 'PipeLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Pipe.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            cases = [
                ('ArchFlow_pipeIO', 'if access != writing goto bad', 'if access == writing goto bad', None),
                ('PipeDirection', 'if access == 2 goto permitted', 'if access == 3 goto permitted',
                 ('eq mode (lit 0x2) ok', 'eq mode (lit 0x3) ok')),
                ('PipeNoAlias', 'if src == dst goto invalid', 'if a == b goto invalid',
                 ('eq src dst (ret', 'eq a b (ret')),
                ('ArchFlow_pipeVector', 'if rc == 0 goto transfer', 'if rc == 1 goto transfer', None),
            ]
            for declaration, before, after, coordinated in cases:
                with self.subTest(declaration=declaration):
                    profile.write_bytes(pinned)
                    source = (HERE / 'Pipe.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'Pipe.form').write_text(source.replace(before, after))
                    plan = (HERE / 'PipeFlow.form').read_text()
                    if coordinated:
                        self.assertEqual(plan.count(coordinated[0]), 1)
                        plan = plan.replace(*coordinated)
                    (root / 'PipeFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Pipe [0-9a-f]{64}$',
                                             b'module Pipe ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {declaration} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
