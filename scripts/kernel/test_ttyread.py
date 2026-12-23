"""Native and guest PTY read controls and repinned proof tests."""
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
#include <poll.h>
#include <pty.h>
#include <stdio.h>
#include <stdlib.h>
#include <termios.h>
#include <unistd.h>
#define REQUIRE(x) do { if (!(x)) return __LINE__; } while (0)
static void sample(int fd, int n, int wait) {
    struct pollfd p = {fd, POLLIN | POLLRDNORM, 0};
    if (poll(&p, 1, wait ? 1000 : 0) < 0) exit(100);
    unsigned char b[32];
    errno = 0;
    int got = read(fd, b, n);
    printf("%x %d %d", p.revents, got, errno);
    for (int i = 0; i < got; i++) printf(" %02x", b[i]);
    puts("");
}
int main(void) {
    int m, s;
    struct termios t;
    REQUIRE(!openpty(&m, &s, NULL, NULL, NULL));
    REQUIRE(!fcntl(m, F_SETFL, O_NONBLOCK));
    REQUIRE(!fcntl(s, F_SETFL, O_NONBLOCK));
    REQUIRE(!tcgetattr(s, &t));
    t.c_lflag &= ~ECHO;
    REQUIRE(!tcsetattr(s, TCSANOW, &t));
    sample(m, 8, 0);
    sample(s, 8, 0);
    REQUIRE(write(m, "ab", 2) == 2);
    sample(s, 8, 0);
    REQUIRE(write(m, "c\nd\n\004ef\004", 8) == 8);
    sample(s, 0, 1);
    sample(s, 2, 1);
    sample(s, 8, 1);
    sample(s, 8, 1);
    sample(s, 8, 1);
    sample(s, 2, 1);
    sample(s, 8, 0);
    cfmakeraw(&t);
    t.c_cc[VMIN] = 0;
    REQUIRE(!tcsetattr(s, TCSANOW, &t));
    sample(s, 8, 0);
    t.c_cc[VMIN] = 1;
    REQUIRE(!tcsetattr(s, TCSANOW, &t));
    sample(s, 8, 0);
    REQUIRE(write(m, "\0\n\004", 3) == 3);
    sample(s, 8, 1);
    REQUIRE(write(s, "xy", 2) == 2);
    sample(m, 1, 1);
    REQUIRE(!close(s));
    sample(m, 8, 1);
    sample(m, 8, 1);
    REQUIRE(!close(m));
    REQUIRE(!openpty(&m, &s, NULL, NULL, NULL));
    REQUIRE(!fcntl(s, F_SETFL, O_NONBLOCK));
    REQUIRE(!close(m));
    sample(s, 8, 1);
    REQUIRE(!close(s));
    return 0;
}
'''


def native_probe(root):
    binary = root / 'ttyread'
    subprocess.run(['cc', '-Wall', '-O2', '-x', 'c', '-', '-o', binary, '-lutil'],
                   input=PROBE.encode(), check=True, timeout=30)
    return binary, subprocess.check_output([binary], cwd=root, timeout=30)


class TtyRead(unittest.TestCase):
    def test_linux(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            binary, native = native_probe(Path(tmp))
            self.assertEqual(native, b'0 -1 11\n' * 3 +
                             b'41 0 0\n41 2 0 61 62\n41 2 0 63 0a\n41 2 0 64 0a\n'
                             b'41 0 0\n41 2 0 65 66\n0 -1 11\n0 0 0\n0 -1 11\n'
                             b'41 3 0 00 0a 04\n41 1 0 78\n51 1 0 79\n10 -1 5\n59 0 0\n')
            for backend in ('--tcg', '--kvm'):
                with self.subTest(backend=backend):
                    result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                             '--elf', '/ttyread', binary, '--', '/ttyread'],
                                            cwd=tmp, stdin=subprocess.DEVNULL,
                                            capture_output=True, timeout=45)
                    self.assertEqual((result.returncode, result.stdout),
                                     (0, b'Form Kernel: x86_64\n' + native +
                                      b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'TtyRead', 'TtyReadFlow', 'TtyReadLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'TtyRead.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, plan_old, plan_new in (
                ('ArchFlow_ptyRead', 'load8 h 87', 'load8 h 86', '', ''),
                ('TtyEntryChecked', 'if n <= avail', 'if n <= n', 'lt avail n', 'lt n n'),
                ('TtyScanChecked', 'if len >= n', 'if len >= avail', 'lt len n', 'lt len avail'),
                ('TtyCopyChecked', 'userOk buf len 1', 'userOk buf len 0',
                 'valid buf len (lit 0x1)', 'valid buf len (lit 0x0)'),
                ('TtyCopyChecked', 'head = head + take', 'head = head + len',
                 'plus head take', 'plus head len'),
                ('TtyCopyChecked', 'kCopy y ring x', 'kCopy y ring len',
                 'ring (sat len first)', 'ring len'),
                ('TtyPollChecked', 'load64 h 144', 'load64 h 136',
                 'read64 h (lit 0x90)', 'read64 h (lit 0x88)'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'TtyRead.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'TtyRead.form').write_text(source.replace(before, after))
                    plan = (HERE / 'TtyReadFlow.form').read_text()
                    if plan_old:
                        self.assertEqual(plan.count(plan_old), 1)
                        plan = plan.replace(plan_old, plan_new)
                    (root / 'TtyReadFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module TtyRead [0-9a-f]{64}$',
                                             b'module TtyRead ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
