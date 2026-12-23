"""Exercise clone3 directly, independently of libc's classic clone fallback."""
from pathlib import Path
import subprocess
import unittest
import test_machine

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/mman.h>
#include <unistd.h>
static unsigned long a[12];
static unsigned char stack[65536] __attribute__((aligned(4096)));
static __thread int marker = 3;
static void *worker(void *arg) {
    if (marker != 3) return NULL;
    marker = 7;
    return arg;
}
static int bad(unsigned long *args, long n, int e) {
    long r = syscall(SYS_clone3, args, n);
    if (!r) _exit(42);
    return r != -1 || errno != e;
}
static int reap(long pid) {
    int s;
    return pid <= 0 || waitpid(pid, &s, 0) != pid || !WIFEXITED(s) || WEXITSTATUS(s) != 19;
}
int main(void) {
    a[4] = SIGCHLD;
    if (bad(a, 63, EINVAL) || bad(a, 4097, E2BIG) || bad(NULL, 64, EFAULT)) return 1;
    a[11] = 1;
    if (bad(a, 89, E2BIG)) return 2;
    a[11] = 0;
    a[0] = SIGCHLD;
    if (bad(a, 64, EINVAL)) return 3;
    a[0] = 0;
    a[6] = 16;
    if (bad(a, 80, EINVAL)) return 4;
    a[6] = 0;
    int pt = -1, ct = -1;
    a[0] = CLONE_PARENT_SETTID | CLONE_CHILD_SETTID;
    a[2] = (uintptr_t)&ct;
    a[3] = (uintptr_t)&pt;
    unsigned long p = (uintptr_t)a, n = sizeof a;
    long pid;
    asm volatile("syscall" : "=a"(pid), "+D"(p), "+S"(n) : "0"(SYS_clone3) : "rcx","r11","memory");
    int regs = p == (uintptr_t)a && n == sizeof a;
    if (!pid) _exit(regs && ct == getpid() && pt == -1 ? 19 : 1);
    if (!regs || pt != pid || ct != -1 || reap(pid)) return 5;
    // No C stack accesses in the vfork child. Verify the downward stack end.
    // A pthread stack includes a protected guard page. Computing the
    // downward initial SP must not require writing the guard itself.
    if (mprotect(stack, 4096, PROT_NONE)) return 8;
    a[0] = CLONE_VM | CLONE_VFORK;
    a[5] = (uintptr_t)stack;
    a[6] = sizeof stack;
    asm volatile("syscall\n\ttest %%rax,%%rax\n\tjnz 1f\n\t"
                 "cmp %%rdx,%%rsp\n\tsete %%dil\n\tmovzbl %%dil,%%edi\n\t"
                 "imul $19,%%edi\n\tmov $60,%%eax\n\tsyscall\n\tud2\n1:"
                 : "=a"(pid) : "0"(SYS_clone3), "D"(a), "S"(64UL), "d"(stack + sizeof stack)
                 : "rcx","r11","memory");
    if (reap(pid)) return 6;
    pthread_t t;
    marker = 5;
    void *result;
    if (pthread_create(&t, NULL, worker, a) || pthread_join(t, &result) ||
        result != a || marker != 5) return 7;
    puts("clone3 ok");
}
'''


class CloneThree(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_repinned(self):
        for name, before, after in (
            ('cloneExtent_tail', 'if i >= size', 'if i > size'),
            ('cloneCall', 'stack = stack + span', 'stack = stack + 1'),
            ('cloneCall_validate', 'call userOk x 1 1', 'call userOk x 1 0'),
            ('cloneTopChecked', 'if span >= x goto invalid', 'if span >= stack goto invalid'),
            ('cloneTopChecked', 'stack = stack + span', 'stack = stack + stack'),
            ('cloneCall', 'tls = load64 args 56', 'tls = load64 args 48'),
            ('cloneCall_validate', 'call userOk pt 4 1', 'call userOk pt 4 0'),
            ('cloneCall_decode', 'if clonePthread == policy', 'if cloneVfork == policy'),
            ('CloneSize', 'if size < 64', 'if size < 63'),
        ):
            with self.subTest(change=before):
                baseline = self._valid_frame('Clone')
                source = self.cwd / 'Clone.form'
                self.assertEqual(source.read_text().count(before), 1)
                source.write_text(source.read_text().replace(before, after))
                if name == 'cloneTopChecked':
                    plan = self.cwd / 'CloneFlow.form'
                    a, b = (('lt span (sat limit base)', 'lt span base') if before.startswith('if')
                            else ('enter (plus base span)', 'enter (plus base base)'))
                    plan.write_text(plan.read_text().replace(a, b, 1))
                elif name == 'CloneSize':
                    plan = self.cwd / 'CloneFlow.form'
                    plan.write_text(plan.read_text().replace('lt size (lit 0x40)', 'lt size (lit 0x3f)', 1))
                else:
                    name = 'ArchFlow_' + name
                self._assert_repinned_rejected(baseline, name.encode())

    def native(self):
        binary = self.cwd / 'clonethree'
        subprocess.run(['cc', '-pthread', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'clone3 ok\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/clonethree', binary, '--', '/clonethree'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)
