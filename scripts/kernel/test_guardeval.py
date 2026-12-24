"""Compare a defensive getppid rule in disposable Linux and guest children."""
import subprocess
import unittest

import test_machine

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stdio.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define ERR(e) BPF_STMT(6, SECCOMP_RET_ERRNO | (e))
#define PASS BPF_STMT(6, SECCOMP_RET_ALLOW)
static struct sock_filter rules[] = {
    BPF_STMT(0x20, 0),
    BPF_JUMP(0x15, SYS_getppid, 1, 0),
    PASS,
    BPF_STMT(0x80, 0),                     // seccomp_data length
    BPF_JUMP(0x15, 64, 1, 0),
    ERR(EINVAL),
    BPF_STMT(0, 0x80000001U),
    BPF_JUMP(0x25, 0x7fffffffU, 1, 0),     // unsigned
    ERR(EINVAL),
    BPF_STMT(0x20, 60),                    // high word of sixth argument
    BPF_JUMP(0x15, 0x12345678, 1, 0),
    PASS,
    BPF_STMT(0x20, 16),                    // low word of first argument
    BPF_JUMP(0x35, 8, 1, 0),
    ERR(EBUSY),
    BPF_JUMP(0x25, 8, 1, 0),
    ERR(ENOENT),
    BPF_JUMP(0x45, 1, 1, 0),
    ERR(ENOTTY),
    BPF_STMT(0x54, 15),
    BPF_STMT(0x44, 32),
    BPF_STMT(0xa4, 3),
    BPF_JUMP(0x15, 42, 1, 0),
    ERR(ENOSPC),
    BPF_STMT(5, 1),
    ERR(EINVAL),
    ERR(EACCES),
};
static long probe(long value, long tag) {
    errno = 0;
    return syscall(SYS_getppid, value, 0L, 0L, 0L, 0L, tag) < 0 ? errno : 0;
}
static int child(void) {
    struct sock_fprog program = {sizeof rules / sizeof rules[0], rules};
    long tag = 0x1234567800000000L;
    long values[] = {7, 8, 10, 11, 25};
    int expected[] = {EBUSY, ENOENT, ENOTTY, ENOSPC, EACCES};
    for (int i = 0; i < 5; ++i) if (probe(values[i], tag)) return 77;
    if (probe(25, 0) || prctl(PR_SET_NO_NEW_PRIVS, 1L, 0L, 0L, 0L)) return 77;
    if (syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &program))
        return errno == EPERM || errno == EACCES || errno == ENOSYS ? 77 : 1;
    for (int i = 0; i < 5; ++i) if (probe(values[i], tag) != expected[i]) return 2+i;
    return probe(25, 0) ? 7 : 0;
}
int main(void) {
    int status;
    pid_t pid = fork();
    if (!pid) _exit(child());
    if (pid < 0 || waitpid(pid, &status, 0) != pid || !WIFEXITED(status)) return 8;
    if (WEXITSTATUS(status)) return WEXITSTATUS(status);
    puts("guard evaluation ok");
    return 0;
}
'''


class GuardEval(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def oracle(self):
        binary = self.cwd / 'guardeval'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        if result.returncode == 77:
            self.skipTest('native policy prevents seccomp comparison')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, b'guard evaluation ok\n')
        return binary, result.stdout

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, expected = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([self.args[0], backend, '--report', '--memory', '256',
                                         '--elf', '/guardeval', binary, '--', '/guardeval'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + expected +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        cases = [
            ('pc = 0', 'pc = 1', '(fetch code len data (lit 0x0)', '(fetch code len data (lit 0x1)'),
            ('len > 4096', 'len > 4097', '0x1000', '0x1001'),
            ('pc >= len', 'pc >= code', 'lt pc len', 'lt pc code'),
            ('pc * 8', 'pc * 4', 'mul pc (lit 0x8)', 'mul pc (lit 0x4)'),
            ('load8 p 2', 'load8 p 3', 'read8 p (lit 0x2)', 'read8 p (lit 0x3)'),
            ('pc + 1', 'pc + 2', 'plus pc (lit 0x1)', 'plus pc (lit 0x2)'),
            ('k > 60', 'k > 61', '0x3c', '0x3d'),
            ('k & 3', 'k & 1', 'band k (lit 0x3)', 'band k (lit 0x1)'),
            ('data + k', 'code + k', 'plus data k', 'plus code k'),
            ('acc ^ k', 'acc | k', 'bxor acc k', 'bor acc k'),
            ('acc > k', 'acc < k', 'lt k acc', 'lt acc k'),
            ('pc + jt', 'pc + jf', 'skip jt', 'skip jf'),
            ('pc + k', 'pc + jf', 'skip k', 'skip jf'),
            ('op == 128', 'op == 129', '(lit 0x80)', '(lit 0x81)'),
            ('0x7fff0000', '0x7ff00000', '0x7fff0000', '0x7ff00000'),
            ('load32 p 4', 'load32 p 0', None, None),
        ]
        for i, (before, after, old, new) in enumerate(cases):
            with self.subTest(change=before):
                baseline = self._valid_frame('GuardEval')
                for file, a, b in [('GuardEval.form', before, after), ('GuardEvalFlow.form', old, new)]:
                    if a is not None:
                        path = self.cwd / file
                        text = path.read_text()
                        self.assertEqual(text.count(a), 1)
                        path.write_text(text.replace(a, b))
                name = b'GuardEntryChecked' if i < 2 else b'GuardStepChecked'
                self._assert_repinned_rejected(baseline, name if old else b'ArchFlow_guardRun_fetch')
