"""Linux x86-64 parent-death ABI and synchronized creator-exit tests.

Run directly for Linux and direct KVM, or pass LinuxPdeath for Linux alone.
PDEATH_KERNEL overrides the absolute path to an already published launcher.
The only test program is the static C fixture below. No external signals.
"""
import os
from pathlib import Path
import platform
import subprocess
import tempfile
import unittest

KERNEL = Path(os.environ.get('PDEATH_KERNEL', Path(__file__).resolve().parents[2] /
                             '.lake/serverless/form-kernel'))
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <linux/sched.h>
#include <signal.h>
#include <sys/syscall.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { dprintf(2, "check line %d errno %d\n", __LINE__, errno); _exit(1); } } while (0)
#define SET(s) prctl(PR_SET_PDEATHSIG, (unsigned long)(s), 0UL, 0UL, 0UL)
#define GET(p) prctl(PR_GET_PDEATHSIG, (p), 0UL, 0UL, 0UL)

static void value(int expected) {
    int v = -1;
    CHECK(GET(&v) == 0 && v == expected);
}
static long long ms(void) {
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return t.tv_sec * 1000LL + t.tv_nsec / 1000000;
}
static void put(int fd, char c) { CHECK(write(fd, &c, 1) == 1); }
static void take(int fd, char c) {
    struct pollfd f = {fd, POLLIN, 0};
    char b;
    CHECK(poll(&f, 1, 3000) == 1 && read(fd, &b, 1) == 1 && b == c);
}
static int reap(pid_t pid) {
    int status;
    CHECK(pid > 0);
    long long end = ms() + 4000;
    for (;;) {
        pid_t p = waitpid(pid, &status, WNOHANG);
        if (p == pid) return status;
        CHECK(p == 0 && ms() < end);
        CHECK(!sched_yield());
    }
}
static void success(pid_t pid) {
    int status = reap(pid);
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 0);
}

static void *sibling(void *unused) {
    (void)unused;
    return NULL;
}

// monitor -> creator -> leaf. Creator stays alive through the arm and
// identity checks. The monitor only permits observation after reaping the
// creator. Private pipes carry all evidence; no reliance on orphan stdout.
static void orphan(int armed, int with_sibling) {
    int ready[2], gate[2], result[2];
    CHECK(!pipe(ready) && !pipe(gate) && !pipe(result));
    pid_t creator = fork();
    CHECK(creator >= 0);
    if (!creator) {
        close(result[0]);
        pid_t original = getpid();
        pid_t leaf = fork();
        CHECK(leaf >= 0);
        if (leaf) {
            close(ready[1]); close(gate[0]); close(result[1]);
            take(ready[0], 'R');
            if (with_sibling) {
                // pthread_create uses CLONE_THREAD. This task did not fork
                // the leaf. Its retirement must not notify the armed leaf.
                pthread_t t;
                CHECK(!pthread_create(&t, NULL, sibling, NULL));
                CHECK(!pthread_join(t, NULL));
                put(gate[1], 'S');
                take(ready[0], 'A');
            }
            _exit(0);
        }
        close(ready[0]); close(gate[1]);
        sigset_t set;
        sigemptyset(&set); sigaddset(&set, SIGTERM);
        CHECK(!sigprocmask(SIG_BLOCK, &set, NULL));
        CHECK(getppid() == original);
        CHECK(!SET(SIGTERM));
        if (!armed) CHECK(!SET(0));
        value(armed ? SIGTERM : 0);
        CHECK(getppid() == original);
        struct timespec zero = {0, 0};
        CHECK(sigtimedwait(&set, NULL, &zero) == -1 && errno == EAGAIN);
        put(ready[1], 'R');
        if (with_sibling) {
            take(gate[0], 'S');
            CHECK(getppid() == original);
            value(SIGTERM);
            CHECK(sigtimedwait(&set, NULL, &zero) == -1 && errno == EAGAIN);
            put(ready[1], 'A');
        }
        close(ready[1]);
        take(gate[0], 'G');
        CHECK(getppid() != original);
        struct timespec limit = {1, 0};
        if (armed) CHECK(sigtimedwait(&set, NULL, &limit) == SIGTERM);
        CHECK(sigtimedwait(&set, NULL, &zero) == -1 && errno == EAGAIN);
        put(result[1], 'D');
        _exit(0);
    }
    close(ready[0]); close(ready[1]); close(gate[0]); close(result[1]);
    success(creator);
    put(gate[1], 'G'); close(gate[1]);
    take(result[0], 'D'); close(result[0]);
}

// Linux follows the creating task, not just its thread group. The thread
// exits only after child readiness. Its process leader stays alive to reap
// and verify the actual default-action termination status, not exit(143).
static int ready[2], gate[2];
static pid_t child;
static void *spawn(void *unused) {
    (void)unused;
    child = fork();
    CHECK(child >= 0);
    if (!child) {
        close(ready[0]); close(gate[1]);
        CHECK(!SET(SIGTERM));
        put(ready[1], 'R');
        take(gate[0], 'N');  // bounded independent failure if no signal
        _exit(2);
    }
    close(ready[1]); close(gate[0]);
    take(ready[0], 'R');
    return NULL;
}
static void thread_exit(void) {
    CHECK(!pipe(ready) && !pipe(gate));
    pthread_t t;
    CHECK(!pthread_create(&t, NULL, spawn, NULL));
    CHECK(!pthread_join(t, NULL));
    int status = reap(child);
    CHECK(WIFSIGNALED(status) && WTERMSIG(status) == SIGTERM);
}

// The creator is the thread-group leader. It exits via SYS_exit, not
// exit_group. A surviving sibling waits for the masked signal receipt before
// allowing the process to exit. Linux reparents within the same thread group,
// so the child's visible parent PID must stay unchanged here.
static void *survivor(void *unused) {
    (void)unused;
    take(gate[0], 'D');
    success(child);
    CHECK(write(1, "ok\n", 3) == 3);
    _exit(0);
}
static void leader_exit(void) {
    CHECK(!pipe(ready) && !pipe(gate));
    pid_t original = getpid();
    child = fork();
    CHECK(child >= 0);
    if (!child) {
        close(ready[0]); close(gate[0]);
        sigset_t set;
        sigemptyset(&set); sigaddset(&set, SIGTERM);
        CHECK(!sigprocmask(SIG_BLOCK, &set, NULL));
        CHECK(!SET(SIGTERM)); value(SIGTERM);
        CHECK(getppid() == original);
        struct timespec zero = {0, 0}, limit = {2, 0};
        CHECK(sigtimedwait(&set, NULL, &zero) == -1 && errno == EAGAIN);
        put(ready[1], 'R');
        CHECK(sigtimedwait(&set, NULL, &limit) == SIGTERM);
        CHECK(getppid() == original);
        CHECK(sigtimedwait(&set, NULL, &zero) == -1 && errno == EAGAIN);
        put(gate[1], 'D');
        _exit(0);
    }
    close(ready[1]); close(gate[1]);
    take(ready[0], 'R');
    pthread_t t;
    CHECK(!pthread_create(&t, NULL, survivor, NULL));
    syscall(SYS_exit, 0);
    CHECK(0);
}

// The shipped agent uses exactly this historical libc clone combination.
// No TLS runtime is installed for the child: only a raw per-task exit.
static unsigned char stack[65536] __attribute__((aligned(16)));
static unsigned char tls[4096] __attribute__((aligned(64)));
static __attribute__((no_stack_protector)) int exit_only(void *unused) {
    (void)unused;
    __asm__ volatile("syscall" : : "a"((long)SYS_exit), "D"(0L) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
static void detached_thread(int detached) {
    enum { flags = CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND |
                   CLONE_THREAD | CLONE_SYSVSEM | CLONE_SETTLS | CLONE_PARENT_SETTID |
                   CLONE_CHILD_CLEARTID | CLONE_DETACHED };
    _Static_assert(flags == 0x7d0f00, "agent clone flags");
    int parent_tid = -1, clear_tid = -1;
    int tid = clone(exit_only, stack + sizeof stack, detached ? flags : flags & ~CLONE_DETACHED,
                    NULL, &parent_tid, tls, &clear_tid);
    CHECK(tid > 0);
    CHECK(parent_tid == tid && tid != getpid());
    // Distinct words prevent a fast child exit from racing PARENT_SETTID.
    long long end = ms() + 3000;
    while (__atomic_load_n(&clear_tid, __ATOMIC_ACQUIRE) != 0) {
        CHECK(ms() < end);
        CHECK(!sched_yield());
    }
    CHECK(parent_tid == tid);
}
static void detached_process(int pidfd) {
    int fd = -1;
    int flags = CLONE_DETACHED | SIGCHLD | (pidfd ? CLONE_PIDFD : 0);
    int pid = clone(exit_only, stack + sizeof stack, flags, NULL, &fd, NULL, NULL);
    int error = errno;
    if (pid > 0) success(pid);
    if (pidfd) CHECK(pid == -1 && error == EINVAL && fd == -1);
    else CHECK(pid > 0);
}
static void detached_clone3(void) {
    struct clone_args a = {.flags = CLONE_DETACHED, .exit_signal = SIGCHLD};
    long pid = syscall(SYS_clone3, &a, sizeof a);
    if (!pid) exit_only(NULL);
    int error = errno;
    if (pid > 0) success(pid);
    CHECK(pid == -1 && error == EINVAL);
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    CHECK(signal(SIGTERM, SIG_DFL) != SIG_ERR);
    sigset_t empty;
    sigemptyset(&empty);
    CHECK(!sigprocmask(SIG_SETMASK, &empty, NULL));
    const char *mode = argv[1];
    if (!strcmp(mode, "controls")) {
        CHECK(!SET(SIGTERM)); value(SIGTERM);
        CHECK(SET(65) == -1 && errno == EINVAL);
        CHECK(SET(-1) == -1 && errno == EINVAL);
        value(SIGTERM);
        CHECK(!SET(0)); value(0);
    } else if (!strcmp(mode, "wide")) {
        CHECK(!SET(SIGUSR1)); value(SIGUSR1);
        CHECK(SET((1UL << 32) + 15UL) == -1 && errno == EINVAL);
        value(SIGUSR1);
    } else if (!strcmp(mode, "pointers")) {
        CHECK(GET((void *)0) == -1 && errno == EFAULT);
        CHECK(GET((void *)1) == -1 && errno == EFAULT);
    } else if (!strcmp(mode, "fork")) {
        CHECK(!SET(SIGTERM));
        pid_t pid = fork();
        CHECK(pid >= 0);
        if (!pid) { value(0); _exit(0); }
        success(pid); value(SIGTERM);
    } else if (!strcmp(mode, "exec")) {
        CHECK(!SET(SIGTERM));
        execl(argv[0], argv[0], "after-exec", (char *)NULL);
        CHECK(0);
    } else if (!strcmp(mode, "after-exec")) {
        value(SIGTERM);
    } else if (!strcmp(mode, "armed")) orphan(1, 0);
    else if (!strcmp(mode, "cleared")) orphan(0, 0);
    else if (!strcmp(mode, "sibling")) orphan(1, 1);
    else if (!strcmp(mode, "leader")) leader_exit();
    else if (!strcmp(mode, "thread")) thread_exit();
    else if (!strcmp(mode, "clone-control")) detached_thread(0);
    else if (!strcmp(mode, "clone-agent")) detached_thread(1);
    else if (!strcmp(mode, "clone-pidfd")) detached_process(1);
    else if (!strcmp(mode, "clone-process")) detached_process(0);
    else if (!strcmp(mode, "clone3-detached")) detached_clone3();
    else CHECK(0);
    puts("ok");
    return 0;
}
'''


@unittest.skipUnless(platform.system() == 'Linux' and platform.machine() == 'x86_64',
                     'Linux x86-64 ABI')
class LinuxPdeath(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name).resolve()
        cls.binary = cls.root / 'pdeath'
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-pthread', '-Wall', '-Wextra',
                        '-x', 'c', '-', '-o', cls.binary], input=PROBE.encode(), cwd=cls.root,
                       check=True, timeout=30, env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(cls.root)})

    def command(self, mode):
        return [self.binary, mode]

    def test_detached(self):
        self.cases(('clone-control', 'clone-agent', 'clone-pidfd', 'clone-process', 'clone3-detached'))

    def test_pdeath(self):
        self.cases(('controls', 'pointers', 'fork', 'exec', 'armed', 'cleared', 'thread',
                     'wide', 'sibling', 'leader'))

    def cases(self, modes):
        for mode in modes:
            with self.subTest(mode=mode):
                result = subprocess.run(self.command(mode), cwd=self.root,
                                        stdin=subprocess.DEVNULL, capture_output=True,
                                        timeout=15, env={'PATH': '/usr/bin:/bin'})
                self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b'ok\n', b''))


class DirectPdeath(LinuxPdeath):
    def command(self, mode):
        return [KERNEL, '--kvm', '--memory', '256', '--wall-ms', '10000',
                '--elf', '/pdeath', self.binary, '--', '/pdeath', mode]


if __name__ == '__main__':
    unittest.main()
