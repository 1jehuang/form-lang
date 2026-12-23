"""SIGPIPE ABI comparisons with coordinated proof mutations."""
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
#include <signal.h>
#include <stdio.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>
static volatile sig_atomic_t hits;
static void handler(int sig) { if (sig == SIGPIPE) ++hits; }
int main(void) {
    struct sigaction action = {.sa_handler = handler};
    sigset_t mask;
    sigemptyset(&mask);
    sigaddset(&mask, SIGPIPE);
    int pair[2];
    if (sigaction(SIGPIPE, &action, NULL) || sigprocmask(SIG_UNBLOCK, &mask, NULL) ||
        socketpair(AF_UNIX, SOCK_STREAM, 0, pair) || shutdown(pair[0], SHUT_WR)) return 1;
    struct iovec io = {"x", 1};
    struct msghdr msg = {.msg_iov = &io, .msg_iovlen = 1};
    struct mmsghdr batch = {.msg_hdr = msg};
    for (int i = 0; i < 6; ++i) {
        int flags = (i & 1) ? MSG_NOSIGNAL : 0;
        errno = 0;
        // Poison the unused fourth argument with the opposite mask.
        long rc = i < 2 ? syscall(SYS_sendmsg, pair[0], &msg, flags, flags ^ MSG_NOSIGNAL)
                        : i < 4 ? send(pair[0], "x", 1, flags)
                        : syscall(SYS_sendmmsg, pair[0], &batch, 1, flags);
        if (rc != -1 || errno != EPIPE) return 2;
        printf("%d\n", (int)hits);
    }
}
'''


class MessageSignal(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'messagesignal'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'1\n1\n2\n2\n3\n3\n'), result.stderr)
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/messagesignal', binary, '--', '/messagesignal'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_pipe(self):
        for name in ('Architecture', 'Pending', 'PendingFlow', 'SignalWaitLaw',
                     'Samples', 'Frame', 'Logic', 'Words', 'Charges'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        arch = self.cwd / 'Architecture.form'
        pinned = arch.read_text()
        frame = self.cwd / 'frame'

        def check(module):
            return subprocess.run([FORM, '--proof-frame', module + '.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=45)

        module = 'Pending'
        proc = segment = 'signalPipe'
        for before, after, plan, changed in (
            ('Frame_rdx', 'Frame_r10', None, None),
            ('Frame_rdx', 'Frame_r10', '0x58', '0x28'),
            ('Frame_r10', 'Frame_rdx', '0x28', '0x58'),
            ('nr == 307', 'nr == 308', '0x133', '0x134'),
            ('nr != 46', 'nr != 47', '0x2e', '0x2f'),
            ('nr != 44', 'nr != 45', '0x2c', '0x2d'),
            ('0x4000', '0x2000', '0x4000', '0x2000'),
            ('flags != 0', 'flags == 0', 'z notify (ret z)', 'z (ret z) notify'),
        ):
            expected = 'PipeFlags' if plan else 'ArchFlow_signalPipe'
            with self.subTest(expected=expected, mutation=after):
                arch.write_text(pinned)
                source = self.cwd / (module + '.form')
                flow = self.cwd / (module + 'Flow.form')
                for path in (source, flow):
                    shutil.copyfile(HERE / path.name, path)
                good = check(module)
                self.assertEqual(good.returncode, 0, good.stderr)
                verified = frame.read_bytes()
                self.assertTrue(verified)
                for path, label, old, new in (
                    (source, 'proc ' + proc + ' ', before, after),
                    (flow, 'def Plan_' + segment + ' ', plan, changed),
                ):
                    if old is not None:
                        prefix, marker, tail = path.read_text().partition(label)
                        self.assertTrue(marker)
                        self.assertIn(old, tail)
                        path.write_text(prefix + marker + tail.replace(old, new, 2 if old == '0x28' else 1))
                stale = check(module)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), verified)
                updated, count = re.subn(r'(?m)^module ' + module + r' [0-9a-f]{64}$',
                                         'module ' + module + ' ' + digest[1].decode(), pinned)
                self.assertEqual(count, 1)
                arch.write_text(updated)
                rejected = check(module)
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {expected} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), verified)


if __name__ == '__main__':
    unittest.main()
