"""Keep 79 glibc workers live across high-slot replacement and child reaping."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'80 live, 2 signal exchanges, 2 reaped, 81 joined\n'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) _exit(100); } while (0)
enum { LIVE = 80, LAST = LIVE - 1, PEER = LAST - 1 };
static pthread_t threads[LIVE];
static pid_t tids[LIVE], leader;
static atomic_int ready, gates[LIVE], ack;
static sigset_t mask;
static _Thread_local volatile sig_atomic_t received;
static _Thread_local volatile int cookie;

static void handler(int sig) {
    if (sig == SIGUSR1) received++;
}

static void wait_for(atomic_int *word, int target) {
    for (;;) {
        int old = atomic_load(word);
        if (old == target) return;
        CHECK(old < target);
        long r = syscall(SYS_futex, word, FUTEX_WAIT_PRIVATE, old, NULL, NULL, 0);
        CHECK(!r || errno == EINTR || errno == EAGAIN);
    }
}

static int wake(atomic_int *word) {
    long n = syscall(SYS_futex, word, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
    CHECK(n == 0 || n == 1);
    return n;
}

static void post(atomic_int *word) {
    atomic_fetch_add(word, 1);
    wake(word);
}

static void *worker(void *arg) {
    int i = (pid_t *)arg - tids;
    pid_t tid = gettid();
    tids[i] = tid;
    CHECK(tid > 0 && tid != leader && getpid() == leader);
    CHECK(!pthread_sigmask(SIG_UNBLOCK, &mask, NULL));
    CHECK(!received);
    cookie = 1234 + i;
    post(&ready);
    if (i == PEER) {
        for (int round = 1; round <= 2; round++) {
            wait_for(&gates[i], round);
            while (received < round) sched_yield();
            CHECK(received == round && !pthread_kill(threads[LAST], SIGUSR1));
        }
        wait_for(&gates[i], 3);
    } else if (i == LAST) {
        // A successful wake must actually find this high-index waiter.
        long r;
        do {
            r = syscall(SYS_futex, &gates[i], FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
        } while (r == -1 && errno == EINTR);
        CHECK(!r && !pthread_kill(threads[PEER], SIGUSR1));
        post(&gates[PEER]);
        while (!received) sched_yield();
        CHECK(received == 1);
        post(&ack);
    } else {
        wait_for(&gates[i], 1);
        CHECK(!received);
    }
    CHECK(gettid() == tid && pthread_equal(pthread_self(), threads[i]));
    if (cookie != 1234 + i) _exit(31);
    return arg;
}

int main(void) {
    leader = getpid();
    CHECK(gettid() == leader);
    struct sigaction sa = {.sa_handler = handler};
    CHECK(!sigemptyset(&sa.sa_mask) && !sigaction(SIGUSR1, &sa, NULL));
    CHECK(!sigemptyset(&mask) && !sigaddset(&mask, SIGUSR1));
    CHECK(!pthread_sigmask(SIG_BLOCK, &mask, NULL));
    pthread_attr_t attr;
    CHECK(!pthread_attr_init(&attr));
    CHECK(!pthread_attr_setstacksize(&attr, 128 * 1024));
    int joined = 0, reaped = 0;
    for (int round = 1; round <= 2; round++) {
        for (int i = round == 1 ? 0 : LAST; i < LIVE; i++) {
            int rc = pthread_create(&threads[i], &attr, worker, &tids[i]);
            if (rc == EAGAIN && round == 1 && i == 63) {
                wait_for(&ready, 63);
                CHECK(write(1, "63 live: EAGAIN\n", 16) == 16);
                _exit(64);
            }
            CHECK(!rc);
        }
        wait_for(&ready, LIVE + round - 1);
        for (int i = 0; i < LIVE; i++) {
            for (int j = 0; j < i; j++) CHECK(tids[i] != tids[j]);
        }
        CHECK(!kill(tids[LAST], 0) && !pthread_kill(threads[LAST], 0));
        pid_t child = fork();
        CHECK(child >= 0);
        if (!child) _exit(40 + round);
        int status;
        CHECK(waitpid(child, &status, 0) == child);
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 40 + round) _exit(32);
        CHECK(waitpid(child, &status, WNOHANG) == -1 && errno == ECHILD);
        reaped++;
        while (!wake(&gates[LAST])) sched_yield();
        wait_for(&ack, round);
        void *result;
        CHECK(!pthread_join(threads[LAST], &result) && result == &tids[LAST]);
        joined++;
    }
    for (int i = 0; i < LAST; i++) post(&gates[i]);
    for (int i = 0; i < LAST; i++) {
        void *result;
        CHECK(!pthread_join(threads[i], &result) && result == &tids[i]);
        joined++;
    }
    CHECK(!pthread_attr_destroy(&attr));
    if (joined != LIVE + 1 || ready != joined) return 33;
    printf("%d live, %d signal exchanges, %d reaped, %d joined\n",
           ready - 1, (int)ack, reaped, joined);
    return 0;
}
'''


class WideThreads(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.probe = self.root / 'probe'

    def native(self, source=PROBE):
        cpu = str(min(os.sched_getaffinity(0)))
        prefix = ['nice', '-n', str(max(0, 12 - os.nice(0))), 'taskset', '-c', cpu]
        subprocess.run([*prefix, 'cc', '-O2', '-Wall', '-Werror', '-pthread', '-x', 'c',
                        '-', '-o', self.probe], input=source.encode(), cwd=self.root,
                       env=dict(os.environ, TMPDIR=str(self.root)), check=True, timeout=30)
        p = subprocess.run([*prefix, self.probe], cwd=self.root, stdin=subprocess.DEVNULL,
                           capture_output=True, timeout=15)
        return p.returncode, p.stdout, p.stderr

    def test_native(self):
        self.assertEqual(self.native(), (0, EXPECTED, b''))

    def test_native_controls(self):
        for original, broken, code in (
            ('cookie = 1234 + i;', 'cookie = 1234 + i + (i == PEER);', 31),
            ('_exit(40 + round);', '_exit(40);', 32),
            ('int joined = 0', 'int joined = -1', 33),
        ):
            with self.subTest(change=broken):
                self.assertEqual(PROBE.count(original), 1)
                self.assertEqual(self.native(PROBE.replace(original, broken)), (code, b'', b''))

    def test_linux_abi(self):
        code, out, err = self.native()
        self.assertEqual((code, out, err), (0, EXPECTED, b''))
        for tasks in (128, 256, 64, 257):
            with self.subTest(tasks=tasks):
                p = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '768',
                                    '--tasks', str(tasks), '--wall-ms', '45000',
                                    '--elf', '/probe', self.probe, '--', '/probe'],
                                   cwd=self.root, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=55)
                if tasks == 257:
                    self.assertEqual((p.returncode, p.stdout, p.stderr),
                                     (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n'))
                    continue
                status, data = (64, b'63 live: EAGAIN\n') if tasks == 64 else (0, out)
                expected = b'Form Kernel: x86_64\n' + data + f'\nForm Kernel: exit {status:#x} \n'.encode()
                self.assertEqual((p.returncode, p.stdout), (status, expected), p.stderr)


if __name__ == '__main__':
    unittest.main()
