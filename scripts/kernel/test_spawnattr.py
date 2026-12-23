"""Compare direct clone3 signal state and glibc self-spawn with Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

EXPECTED = 'clone3 clear+conflict ok\nposix_spawn exec+ENOENT parent intact\n'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/sched.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

// x86-64 kernel layout, not libc's struct sigaction. No signals sent.
struct action { void (*handler)(int); unsigned long flags, restorer, mask; };
static struct action original[2];
static const int signals[] = {SIGUSR1, SIGUSR2};
static void caught(int sig) { (void)sig; }
#define BIT(s) (1UL << ((s)-1))

static int read_action(int i, struct action *out) {
    return syscall(SYS_rt_sigaction, signals[i], NULL, out, 8UL);
}

static int state(int parent) {
    unsigned long mask = 0;
    if (syscall(SYS_rt_sigprocmask, SIG_SETMASK, NULL, &mask, 8UL) ||
        mask != BIT(SIGUSR2)) return 1;
    for (int i = 0; i < 2; ++i) {
        struct action a;
        if (read_action(i, &a)) return 2;
        if (parent) {
            if (memcmp(&a, &original[i], sizeof a)) return 3;
        } else if (a.handler != (i ? SIG_DFL : SIG_IGN) || a.flags ||
                   a.restorer || a.mask) return 4+i;
    }
    return 0;
}

static int failed(pid_t pid, int code) {
    int status;
    return pid <= 0 || waitpid(pid, &status, 0) != pid || !WIFEXITED(status) ||
           WEXITSTATUS(status) != code || state(1);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "child")) return 40 + state(0);
    if (argc != 1) return 6;
    unsigned long mask = BIT(SIGUSR2);
    if (syscall(SYS_rt_sigprocmask, SIG_SETMASK, &mask, NULL, 8UL)) return 7;
    for (int i = 0; i < 2; ++i) {
        struct sigaction sa = {.sa_handler = i ? caught : SIG_IGN, .sa_flags = SA_RESTART};
        sigemptyset(&sa.sa_mask);
        sigaddset(&sa.sa_mask, SIGTERM);
        struct action *a = &original[i];
        if (sigaction(signals[i], &sa, NULL) || read_action(i, a) ||
            a->handler != sa.sa_handler || !(a->flags & SA_RESTART) ||
            !a->restorer || a->mask != BIT(SIGTERM)) return 8;
    }
    if (state(1)) return 9;
    struct clone_args args = {.flags = CLONE_CLEAR_SIGHAND, .exit_signal = SIGCHLD};
    long child = syscall(SYS_clone3, &args, sizeof args);
    if (!child) _exit(state(0));
    if (failed(child, 0)) return 10;
    // Require spawn-style clone3 even if libc retries with legacy clone.
    // Child exits directly on the new stack, never returning through C.
    static unsigned char stack[65536] __attribute__((aligned(16)));
    args.stack = (unsigned long)stack;
    args.stack_size = sizeof stack;
    args.flags |= CLONE_VM | CLONE_VFORK;
    for (int conflict = 0; conflict <= 1; ++conflict) {
        if (conflict) args.flags |= CLONE_SIGHAND;
        asm volatile("syscall; test %%rax, %%rax; jnz 1f; mov $60, %%eax; "
                     "mov $23, %%edi; syscall; ud2; 1:"
                     : "=a"(child) : "0"(SYS_clone3), "D"(&args), "S"(sizeof args)
                     : "rcx", "r11", "cc", "memory");
        if (!conflict && failed(child, 23)) return 11;
        if (conflict && (child != -EINVAL || state(1))) return 12;
    }
    puts("clone3 clear+conflict ok");
    char *av[] = {argv[0], "child", NULL}, *env[] = {NULL};
    pid_t pid = -1;
    if (posix_spawn(&pid, argv[0], NULL, NULL, av, env) || failed(pid, 40)) return 13;
    if (posix_spawn(&pid, "./spawnattr-missing", NULL, NULL, av, env) != ENOENT ||
        state(1)) return 14;
    puts("posix_spawn exec+ENOENT parent intact");
    return 0;
}
'''


class SpawnProof(unittest.TestCase):
    def test_repinned(self):
        import test_machine
        check = test_machine.FormArchitecture()
        self.addCleanup(check.doCleanups)
        check.setUp()
        for module, law, old, new, plan, changed in (
            ('Clone', 'checkedCloneSharing', 'flags & 0x100000800', 'flags & 0x100000000',
             'eq (band flags conflict) conflict', 'eq (band flags (lit 0x100000000)) conflict'),
            ('Clone', 'checkedCloneSharing', 'if policy == 0x4100', 'if policy == 0x4000',
             'eq policy (lit 0x4100) process', 'eq policy (lit 0x4000) process'),
            ('Clone', 'checkedSealGroup', 'dst = child + 2048', 'dst = child + 2056',
             'let flush := defaults (plus child (lit 0x800))',
             'let flush := defaults (plus child (lit 0x808))'),
            ('Clone', 'checkedSealGroup', 'flags & cloneClear\nif x == 0 goto publish',
             'flags & cloneClear\nif x != 0 goto publish',
             'z ready flush;', 'z flush ready;'),
            ('Clone', 'ArchFlow_cloneCall_decode', 'decode:\nx = flags & cloneOptions',
             'decode:\nx = flags & 0x1380000', None, None),
            ('Signals', 'checkedResetHead', 'n = 64\nagain:', 'n = 63\nagain:',
             'again entry (lit 0x40)', 'again entry (lit 0x3f)'),
            ('Signals', 'checkedResetStep', 'if h == 1 goto ignored', 'if h == 2 goto ignored',
             'eq handler one clear', 'eq handler (lit 0x2) clear'),
            ('Signals', 'checkedResetStep', 'store64 p 0 24\np = p + 32', 'store64 p 0 16\np = p + 32',
             'store entry (lit 0x18) z advance', 'store entry (lit 0x10) z advance'),
            ('Signals', 'checkedResetStep', 'p = p + 32\nn = n - 1', 'p = p + 64\nn = n - 1',
             'again (plus entry (lit 0x20))', 'again (plus entry (lit 0x40))'),
        ):
            with self.subTest(law=law, old=old):
                baseline = check._valid_frame(module)
                for suffix, a, b in (('', old, new), ('Flow', plan, changed)):
                    if a is not None:
                        path = check.cwd / (module + suffix + '.form')
                        text = path.read_text()
                        self.assertEqual(text.count(a), 1, a)
                        path.write_text(text.replace(a, b))
                check._assert_repinned_rejected(baseline, law.encode())


class SpawnAttr(unittest.TestCase):
    def native(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        (work / 'home').mkdir()
        env = dict(PATH='/usr/bin', LC_ALL='C', HOME=str(work / 'home'), TMPDIR=str(work))
        pin = ['/usr/bin/taskset', '-c', str(min(os.sched_getaffinity(0)))]
        binary = work / 'spawnattr'
        subprocess.run([*pin, 'cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=source, text=True, cwd=work, env=env, check=True, timeout=30)
        output = subprocess.check_output([*pin, binary], cwd=work, env=env, text=True,
                                         stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT,
                                         timeout=15)
        self.assertEqual(output, EXPECTED)
        return binary, output

    def test_native(self):
        self.native()

    def test_mismatch(self):
        with self.assertRaises(AssertionError):
            self.native(PROBE.replace('exec+ENOENT', 'exec+ENOSYS'))

    def test_guest(self):
        import test_machine
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf('/spawnattr', binary)
                expected = test_machine.FormKernel.banner.decode() + output
                self.assertEqual(app.launch('/spawnattr'), expected)


if __name__ == '__main__':
    unittest.main()
