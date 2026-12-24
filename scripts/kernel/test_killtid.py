"""Nonleader kill ABI comparisons with coordinated proof mutations."""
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
#include <pthread.h>
#include <sys/syscall.h>
#include <unistd.h>

static int ready[2], done[2];
static volatile sig_atomic_t hits;
static void handler(int sig) { if (sig == SIGUSR1) ++hits; }

static void *worker(void *arg) {
    pid_t tid = syscall(SYS_gettid);
    char c;
    if (write(ready[1], &tid, sizeof tid) != sizeof tid || read(done[0], &c, 1) != 1)
        _exit(10);
    return NULL;
}

int main(void) {
    struct sigaction sa = {.sa_handler = handler};
    sigset_t mask;
    sigemptyset(&mask);
    sigaddset(&mask, SIGUSR1);
    pthread_t thread;
    pid_t tid, pid = getpid();
    // Only the caller can accept SIGUSR1. Direct TID delivery leaves it blocked.
    if (pipe(ready) || pipe(done) || sigaction(SIGUSR1, &sa, NULL) ||
        pthread_sigmask(SIG_BLOCK, &mask, NULL) || pthread_create(&thread, NULL, worker, NULL) ||
        read(ready[0], &tid, sizeof tid) != sizeof tid || tid <= 0 || tid == pid ||
        pthread_sigmask(SIG_UNBLOCK, &mask, NULL)) return 1;
    if (kill(pid, 0) || kill(0, 0) || kill(tid, 0) || syscall(SYS_tkill, tid, 0) ||
        syscall(SYS_tgkill, pid, tid, 0)) return 2;
    if (syscall(SYS_tgkill, tid, tid, 0) != -1 || errno != ESRCH) return 3;
    if (kill(0x7fffffff, 0) != -1 || errno != ESRCH) return 4;
    if (syscall(SYS_tkill, 0x7fffffff, 0) != -1 || errno != ESRCH) return 5;
    if (hits || kill(tid, SIGUSR1) || hits != 1) return 6;
    if (write(done[1], "x", 1) != 1 || pthread_join(thread, NULL)) return 7;
    puts("killtid ok");
}
'''


class KillTid(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'killtid'
        subprocess.run(['cc', '-pthread', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'killtid ok\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/killtid', binary, '--', '/killtid'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_lookup(self):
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
        proc = 'signalRequest'
        for before, after, plan, changed in (
            ('load64 t 16', 'load64 t 8', None, None),
            ('load64 t 16', 'load64 t 8', 'load member (lit 0x10)', 'load member (lit 0x8)'),
            ('load64 pid 8', 'load64 pid 16', 'load g (lit 0x8)', 'load g (lit 0x10)'),
            ('if tid != 0 goto missing', 'if tid == 0 goto missing',
             'eq tid z retry missing', 'eq tid z missing retry'),
            ('signalTarget 0 pid sig', 'signalTarget pid 0 sig',
             'target z pid number', 'target pid z number'),
            ('if t == 0 goto missing', 'if pid == 0 goto missing',
             'eq member z missing', 'eq pid z missing'),
            ('signalTarget pid 0 sig', 'signalTarget 0 pid sig',
             'target group z number', 'target z group number'),
        ):
            expected = 'KillTid' if plan else 'ArchFlow_signalRequest_send'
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
                    (flow, 'def JSR2_send ', plan, changed),
                ):
                    if old is not None:
                        prefix, marker, tail = path.read_text().partition(label)
                        self.assertTrue(marker)
                        self.assertIn(old, tail)
                        path.write_text(prefix + marker + tail.replace(old, new, 1))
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
