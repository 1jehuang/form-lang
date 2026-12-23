"""Signal wait and queue ABI comparisons with coordinated proof mutations."""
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
#include <stdint.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <unistd.h>

#define BIT(s) (1UL << ((s)-1))
#define CHECK(c) do { if (!(c)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(c,e) CHECK((c) == -1 && errno == (e))
#define WAIT(set,info,ts) syscall(SYS_rt_sigtimedwait, set, info, ts, 8UL)
static volatile sig_atomic_t seen, during, alarms;
static void caught(int sig, siginfo_t *i, void *ctx) {
    if (sig == SIGALRM) {
        alarms++;
        return;
    }
    unsigned long mask = 0;
    if (sig == SIGUSR1 && i->si_code == SI_QUEUE && i->si_value.sival_int == 123)
        seen++;
    if (!syscall(SYS_rt_sigprocmask, SIG_SETMASK, NULL, &mask, 8UL))
        during = (mask & BIT(SIGUSR1)) && !(mask & BIT(SIGUSR2));
}
int main(void) {
    unsigned long set = BIT(SIGUSR1) | BIT(SIGUSR2) | BIT(40) | BIT(SIGALRM);
    unsigned long empty = 0, pending = 0, restored = 0;
    long zero[2] = {0}, bad[2] = {0,1000000000}, shortwait[2] = {0,1000000};
    long limit[2] = {2,0};
    int pid = getpid(), tid = syscall(SYS_gettid);
    siginfo_t q = {0}, out = {0};
    q.si_code = SI_QUEUE;
    q.si_pid = pid;
    q.si_uid = 1000;
    q.si_value.sival_ptr = (void *)0xabcdef0123456789UL;
    CHECK(!syscall(SYS_rt_sigprocmask, SIG_SETMASK, &set, NULL, 8UL));
    ERR(syscall(SYS_rt_sigtimedwait, &set, NULL, zero, 7UL), EINVAL);
    ERR(WAIT(&set, NULL, bad), EINVAL);
    ERR(WAIT(&set, NULL, (void *)1), EFAULT);
    ERR(WAIT((void *)1, NULL, zero), EFAULT);
    ERR(WAIT(&set, NULL, zero), EAGAIN);
    ERR(WAIT(&set, NULL, shortwait), EAGAIN);
    ERR(syscall(SYS_rt_sigsuspend, &empty, 7UL), EINVAL);
    ERR(syscall(SYS_rt_sigsuspend, (void *)1, 8UL), EFAULT);
    ERR(syscall(SYS_rt_sigqueueinfo, pid, 40, (void *)1), EFAULT);
    ERR(syscall(SYS_rt_tgsigqueueinfo, pid, tid, 40, (void *)1), EFAULT);
    ERR(syscall(SYS_rt_sigqueueinfo, pid, 65, &q), EINVAL);
    ERR(syscall(SYS_rt_tgsigqueueinfo, pid, 0, 40, &q), EINVAL);
    ERR(syscall(SYS_rt_tgsigqueueinfo, pid, 0x7fffffff, 40, &q), ESRCH);
    puts("guards");
    CHECK(!syscall(SYS_rt_sigqueueinfo, pid, 40, &q));
    q.si_value.sival_int = 123;
    CHECK(!syscall(SYS_rt_sigqueueinfo, pid, SIGUSR1, &q));
    CHECK(!kill(pid, SIGUSR1));
    CHECK(!syscall(SYS_rt_sigpending, &pending, 8UL));
    CHECK(pending == (BIT(SIGUSR1) | BIT(40)));
    CHECK(WAIT(&set, &out, zero) == SIGUSR1);
    CHECK(out.si_signo == SIGUSR1 && out.si_value.sival_int == 123 && out.si_code == SI_QUEUE);
    CHECK(WAIT(&set, &out, limit) == 40);
    CHECK(out.si_pid == pid && out.si_uid == 1000 && out.si_code == SI_QUEUE);
    CHECK((uintptr_t)out.si_value.sival_ptr == 0xabcdef0123456789UL);
    // A higher thread-directed signal wins over a lower shared one.
    CHECK(!kill(pid, SIGUSR2));
    CHECK(!syscall(SYS_rt_tgsigqueueinfo, pid, tid, 40, &q));
    CHECK(WAIT(&set, &out, zero) == 40 && out.si_value.sival_int == 123);
    ERR(WAIT(&set, (void *)1, zero), EFAULT);
    ERR(WAIT(&set, NULL, zero), EAGAIN);
    puts("dequeued");
    struct itimerval timer = {.it_value = {.tv_usec = 30000}};
    CHECK(!setitimer(ITIMER_REAL, &timer, NULL));
    CHECK(WAIT(&set, NULL, limit) == SIGALRM);
    puts("retry");
    struct sigaction action = {.sa_sigaction = caught, .sa_flags = SA_SIGINFO};
    CHECK(!sigaction(SIGUSR1, &action, NULL));
    CHECK(!syscall(SYS_rt_sigqueueinfo, pid, SIGUSR1, &q));
    ERR(syscall(SYS_rt_sigsuspend, &empty, 8UL), EINTR);
    CHECK(!syscall(SYS_rt_sigprocmask, SIG_SETMASK, NULL, &restored, 8UL));
    CHECK(seen == 1 && during && restored == set);
    CHECK(!sigaction(SIGALRM, &action, NULL));
    CHECK(!setitimer(ITIMER_REAL, &timer, NULL));
    ERR(syscall(SYS_rt_sigsuspend, &empty, 8UL), EINTR);
    CHECK(!syscall(SYS_rt_sigprocmask, SIG_SETMASK, NULL, &restored, 8UL));
    CHECK(alarms == 1 && restored == set);
    puts("restored");
}
'''


class SignalWait(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'signalwait'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'guards\ndequeued\nretry\nrestored\n'), result.stderr)
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/signalwait', binary, '--', '/signalwait'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_wait(self):
        for name in ('Architecture', 'Pending', 'PendingFlow', 'SignalWaitLaw',
                     'Samples', 'Frame', 'Logic', 'Words', 'Charges', 'Delivery', 'DeliveryFlow'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        arch = self.cwd / 'Architecture.form'
        pinned = arch.read_text()
        frame = self.cwd / 'frame'

        def check(module):
            return subprocess.run([FORM, '--proof-frame', module + '.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=45)

        for module, proc, segment, before, after, plan, changed, expected in (
            ('Pending', 'signalQueued', 'signalQueued_check',
             'userOk info 128 0', 'userOk info 127 0',
             'userOk info (lit 0x80)', 'userOk info (lit 0x7f)', 'QueuedDenied'),
            ('Pending', 'signalTimed', 'signalTimed_input',
             'userOk set 8 0', 'userOk set 4 0',
             'userOk ptr (lit 0x8)', 'userOk ptr (lit 0x4)', 'TimedReadable'),
            ('Pending', 'signalTimed', 'signalTimed_input',
             'wanted & 0xfffffffffffbfeff', 'wanted & 0xffffffffffffffff',
             'band bits (lit 0xfffffffffffbfeff)', 'band bits (lit 0xffffffffffffffff)', 'TimedReadable'),
            ('Pending', 'signalTimed', 'signalTimed_inspect',
             'pending & wanted', 'pending | wanted',
             'band pending wanted', 'bor pending wanted', 'TimedHit'),
            ('Pending', 'signalSuspend', 'signalSuspend',
             'userOk ptr 8 0', 'userOk ptr 4 0',
             'userOk ptr (lit 0x8)', 'userOk ptr (lit 0x4)', 'SuspendDenied'),
            ('Pending', 'signalSuspend', 'signalSuspend_scan',
             'mask & pending', 'mask | pending',
             'band (bxor mask', 'bor (bxor mask', 'SuspendBlocked'),
            ('Delivery', 'deliveryOriginal', 'deliveryOriginal',
             'load64 s 48', 'load64 s 56',
             'rd s (lit 0x30)', 'rd s (lit 0x38)', 'DeliverySuspended'),
            ('Pending', 'signalConsume', 'signalConsume_rank',
             'userOk info 128 1', 'userOk info 128 0',
             'userOk info (lit 0x80) one', 'userOk info (lit 0x80) z', 'ConsumeDenied'),
            ('Pending', 'signalQueue', 'signalQueue_wake',
             'load64 t 248', 'load64 t 240', None, None, 'ArchFlow_signalQueue_wake'),
            ('Delivery', 'deliverFrame', 'deliverFrame_layoutFrame',
             'store64 info detail 24', 'store64 info detail 32', None, None, 'ArchFlow_deliverFrame_layoutFrame'),
        ):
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
                if segment == proc:
                    head = rf'^flow {proc} (\w+)'
                else:
                    cut = segment.removeprefix(proc + '_')
                    head = rf'^cut {proc} {cut} (\w+)'
                model, = re.findall(head, pinned, re.M)
                for path, label, old, new in (
                    (source, 'proc ' + proc + ' ', before, after),
                    (flow, 'def ' + model + ' ', plan, changed),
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
