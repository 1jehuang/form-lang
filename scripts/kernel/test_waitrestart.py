"""A caught signal restarts only eligible waits, via the user return frame."""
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
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static volatile sig_atomic_t seen;
static void caught(int sig) { seen = sig; }

static int check(int use_id, int restart) {
    struct sigaction action = {.sa_handler = caught, .sa_flags = restart ? SA_RESTART : 0};
    siginfo_t info = {0};
    int status = -1;
    seen = 0;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGUSR1, &action, NULL)) return 1;
    pid_t parent = getpid(), pid = fork();
    if (pid < 0) return 2;
    if (!pid) {
        /* Sender's disposition must not determine the parent's restart. */
        action.sa_flags ^= SA_RESTART;
        if (sigaction(SIGUSR1, &action, NULL)) _exit(31);
        usleep(100000);
        if (kill(parent, SIGUSR1)) _exit(32);
        usleep(50000);
        _exit(23);
    }
    long rc = use_id ? syscall(SYS_waitid, P_PID, pid, &info, WEXITED, NULL)
                     : syscall(SYS_wait4, pid, &status, 0, NULL);
    if (seen != SIGUSR1) return 3;
    if (!restart) {
        if (rc != -1 || errno != EINTR || status != -1 || info.si_pid) return 4;
        rc = waitpid(pid, &status, 0);
    } else if (use_id) {
        if (rc || info.si_pid != pid || info.si_code != CLD_EXITED || info.si_status != 23) return 5;
    }
    if (!(use_id && restart) && (rc != pid || status != (23 << 8))) return 6;
    if (waitpid(pid, NULL, WNOHANG) != -1 || errno != ECHILD) return 7;
    return 0;
}

int main(void) {
    for (int id = 0; id < 2; ++id) {
        for (int restart = 0; restart < 2; ++restart) {
            int error = check(id, restart);
            if (error) return 20 * id + 10 * restart + error;
            puts(restart ? "restart" : "EINTR");
        }
    }
    return 0;
}
'''


class WaitRestart(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'waitrestart'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'EINTR\nrestart\n' * 2), result.stderr)
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/waitrestart', binary, '--', '/waitrestart'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_restart(self):
        for name in ('Architecture', 'Pending', 'PendingFlow', 'SignalWaitLaw',
                     'Samples', 'Frame', 'Logic', 'Words', 'Charges'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        arch = self.cwd / 'Architecture.form'
        pinned = arch.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Pending.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=45)

        good = check()
        self.assertEqual(good.returncode, 0, good.stderr)
        verified = frame.read_bytes()
        self.assertTrue(verified)
        for guard, wrong, plan, changed in (
            ('value == 61', 'value == 23', 'nr (lit 0x3d)', 'nr (lit 0x17)'),
            ('value != 247', 'value != 35', 'nr (lit 0xf7)', 'nr (lit 0x23)'),
            ('handler < 2', 'handler < 1', 'handler (lit 0x2)', 'handler (lit 0x1)'),
            ('flags & 0x10000000', 'flags & 4', 'flags (lit 0x10000000)', 'flags (lit 0x4)'),
            ('old != 256', 'old != 14', 'vector (lit 0x100)', 'vector (lit 0xe)'),
            ('old != 35', 'old != 8', 'cs (lit 0x23)', 'cs (lit 0x8)'),
            ('ip < 0x400002', 'ip < 2', 'ip (lit 0x400002)', 'ip (lit 0x2)'),
            ('ip - 2', 'ip - 1', 'sat ip (lit 0x2)', 'sat ip (lit 0x1)'),
            ('store64 t ip 392', 'store64 t ip 368', 'store t (lit 0x188)', 'store t (lit 0x170)'),
        ):
            with self.subTest(guard=guard):
                arch.write_text(pinned)
                for name, label, old, new in (
                    ('Pending.form', 'proc signalQueue ', guard, wrong),
                    ('PendingFlow.form', 'def JSQ_wake ', plan, changed),
                ):
                    prefix, marker, tail = (HERE / name).read_text().partition(label)
                    self.assertTrue(marker)
                    self.assertIn(old, tail)
                    (self.cwd / name).write_text(prefix + marker + tail.replace(old, new, 1))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), verified)
                updated, count = re.subn(r'(?m)^module Pending [0-9a-f]{64}$',
                                         'module Pending ' + digest[1].decode(), pinned)
                self.assertEqual(count, 1)
                arch.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, b'declaration RetryAbort failed type checking\n')
                self.assertEqual(frame.read_bytes(), verified)


if __name__ == '__main__':
    unittest.main()
