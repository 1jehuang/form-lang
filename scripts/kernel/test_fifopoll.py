"""Compare named FIFO poll and level-triggered epoll with Linux."""
import os
import re
import shutil
from pathlib import Path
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
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(c) do { if (!(c)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
static int expect(int r, int ep, int bits) {
    struct pollfd p = {r, POLLIN, -1};
    struct epoll_event ev = {0};
    CHECK(poll(&p, 1, 0) == !!bits && p.revents == bits);
    CHECK(epoll_wait(ep, &ev, 1, 0) == !!bits);
    CHECK(!bits || (ev.events == bits && ev.data.u64 == 0x123456789ULL));
    return 0;
}
int main(void) {
    char c;
    CHECK(mkfifo("channel", 0600) == 0);
    int r = open("channel", O_RDONLY | O_NONBLOCK);
    int ep = epoll_create1(0);
    struct epoll_event ev = {.events = EPOLLIN, .data.u64 = 0x123456789ULL};
    CHECK(r >= 0 && ep >= 0 && epoll_ctl(ep, EPOLL_CTL_ADD, r, &ev) == 0);
    CHECK(!expect(r, ep, 0) && read(r, &c, 1) == 0);
    for (int i = 0; i < 2; ++i) {
        int w = open("channel", O_WRONLY | O_NONBLOCK);
        CHECK(w >= 0 && !expect(r, ep, 0));
        CHECK(read(r, &c, 1) == -1 && errno == EAGAIN);
        CHECK(write(w, "x", 1) == 1 && !expect(r, ep, POLLIN));
        CHECK(close(w) == 0 && !expect(r, ep, POLLIN | POLLHUP));
        CHECK(read(r, &c, 1) == 1 && c == 'x');
        CHECK(!expect(r, ep, POLLHUP) && read(r, &c, 1) == 0);
    }
    CHECK(close(ep) == 0 && close(r) == 0 && unlink("channel") == 0);
    puts("fifo ok");
    return 0;
}
'''

class FifoPoll(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'fifopoll'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout), (0, b'fifo ok\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_repinned_fifo(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Poll', 'PollFlow', 'PollMaskLaw', 'PollHandleLaw',
                         'SelectLaw', 'FdHandleEq', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Poll.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for before, after, op, replacement, law in (
                ('if kind == 23 goto fifoFd', 'if kind == 24 goto fifoFd',
                 'eq kind (lit 0x17)', 'eq kind (lit 0x18)', 'FifoPollChecked'),
                ('call fifoReady desc', 'call fifoReady kind',
                 'fifo desc finish', 'fifo kind finish', 'FifoPollChecked'),
                ('call fifoReady desc\nreturn bits', 'call fifoReady desc\nreturn 0',
                 'fifo desc finish', 'fifo desc (fun (mask : V) => ret (lit 0x0))',
                 'FifoPollChecked'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'Poll.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'Poll.form').write_text(source.replace(before, after))
                    plan = (HERE / 'PollFlow.form').read_text()
                    if op:
                        self.assertEqual(plan.count(op), 1)
                        plan = plan.replace(op, replacement)
                    (root / 'PollFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Poll [0-9a-f]{64}$',
                                             b'module Poll ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {law} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/fifopoll', binary, '--', '/fifopoll'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
