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
#include <sys/sendfile.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
int main(void) {
    int p[2], q[2], nb = SPLICE_F_NONBLOCK;
    int a = open("source", O_RDWR|O_CREAT|O_TRUNC, 0600);
    int b = open("output", O_RDWR|O_CREAT|O_TRUNC, 0600);
    int ro = open("output", O_RDONLY);
    int app = open("output", O_WRONLY|O_APPEND);
    CHECK(a >= 0 && b >= 0 && ro >= 0 && app >= 0);
    CHECK(!pipe(p) && !pipe2(q, O_NONBLOCK));
    CHECK(write(a, "abcdef", 6) == 6);
    off_t x = 2, y = 4, neg = -1;
    char buf[32] = {0};
    CHECK(sendfile(b, a, &x, 2) == 2 && x == 4);
    CHECK(lseek(a, 0, SEEK_CUR) == 6 && lseek(b, 0, SEEK_CUR) == 2);
    CHECK(sendfile(b, a, NULL, 3) == 0);
    ERR(sendfile(app, a, &x, 1), EINVAL);
    ERR(sendfile(ro, a, &x, 1), EBADF);
    ERR(sendfile(b, a, &neg, 1), EINVAL);
    ERR(sendfile(b, a, (void *)1, 1), EFAULT);
    CHECK(sendfile(p[1], a, &x, 9) == 2 && x == 6);
    ERR(tee(p[0], p[1], 1, nb), EINVAL);
    ERR(splice(p[0], &x, b, NULL, 1, nb), ESPIPE);
    ERR(splice(p[0], NULL, b, (void *)1, 1, nb), EFAULT);
    ERR(splice(p[0], NULL, ro, NULL, 1, nb), EBADF);
    ERR(splice(p[0], NULL, b, NULL, 1, 16), EINVAL);
    CHECK(tee(p[0], q[1], 8, nb) == 2);
    CHECK(splice(p[0], NULL, b, &y, 7, nb) == 2 && y == 6);
    CHECK(lseek(b, 0, SEEK_CUR) == 2);
    CHECK(pread(b, buf, 6, 0) == 6 && !memcmp(buf,"cd\0\0ef",6));
    ERR(tee(p[0], q[1], 1, nb), EAGAIN);
    ERR(splice(p[0], NULL, b, NULL, 1, nb), EAGAIN);
    CHECK(splice(q[0], NULL, p[1], NULL, 1, nb) == 1);
    CHECK(read(q[0], buf, 2) == 1 && buf[0] == 'f');
    CHECK(read(p[0], buf, 2) == 1 && buf[0] == 'e');
    x = 1;
    CHECK(splice(a, &x, q[1], NULL, 3, 0) == 3 && x == 4);
    CHECK(lseek(a, 0, SEEK_CUR) == 6);
    CHECK(read(q[0], buf, 8) == 3 && !memcmp(buf,"bcd",3));
    ERR(splice(q[0], NULL, b, NULL, 1, 0), EAGAIN);
    ERR(splice(a, NULL, b, NULL, 1, 0), EINVAL);
    CHECK(!splice(-1, NULL, -1, NULL, 0, 0));
    CHECK(!tee(-1, -1, 0, 0));
    CHECK(lseek(a, 0, SEEK_SET) == 0);
    CHECK(sendfile(b, a, NULL, 2) == 2 && lseek(a, 0, SEEK_CUR) == 2);
    struct iovec v[2] = {{"12",2},{"34",2}}, r = {buf,4};
    ERR(vmsplice(p[0], &r, 1, nb), EAGAIN);
    CHECK(vmsplice(p[1], v, 2, nb) == 4);
    CHECK(vmsplice(p[0], &r, 1, nb) == 4 && !memcmp(buf,"1234",4));
    /* Fill to the implementation's own capacity. A failed sink must
       neither consume the source pipe nor advance either kind of offset. */
    static char page[4096];
    while (write(q[1], page, sizeof page) == sizeof page) {}
    CHECK(errno == EAGAIN);
    CHECK(write(p[1], "Z", 1) == 1);
    ERR(splice(p[0], NULL, q[1], NULL, 1, nb), EAGAIN);
    CHECK(read(p[0], buf, 1) == 1 && buf[0] == 'Z');
    x = 0;
    ERR(sendfile(q[1], a, &x, 1), EAGAIN);
    CHECK(x == 0 && lseek(a, 0, SEEK_CUR) == 2);
    CHECK(!close(p[1]));
    CHECK(!splice(p[0], NULL, b, NULL, 1, nb));
    puts("pipe transfers ok");
    return 0;
}
'''


class SplicePipe(unittest.TestCase):
    def reference(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=15)
        self.assertEqual((native.returncode, native.stdout), (0, b'pipe transfers ok\n'))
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
                ('ArchFlow_pipeMove_commit', 'tmp = flags & 16', 'tmp = flags & 8', None),
                ('ArchFlow_pipeMove_sink', 'q = call storageSlot b q', 'q = call storageSlot a q', None),
                ('ArchFlow_pipeMove', 'avail = avail - x', 'avail = avail + x', None),
                ('ArchFlow_pipeMove_block', 'tmp = flags & 2\nif tmp != 0 goto again', 'tmp = flags & 4\nif tmp != 0 goto again', None),
                ('ArchFlow_pipeVector', 'if flags >= 8 goto gift', 'if flags >= 9 goto gift', None),
                ('PipeTeePreserves', 'tmp = flags & 16', 'tmp = flags & 8',
                 ('band flags (lit 0x10)', 'band flags (lit 0x8)')),
                ('PipeClamped', 'count > room goto short', 'count < room goto short',
                 ('lt room count\n  (ret room)', 'lt count room\n  (ret room)')),
                ('PipePermitted', 'mode == 1 goto bad', 'mode == 2 goto bad',
                 ('eq mode1 (lit 0x1)', 'eq mode1 (lit 0x2)')),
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
