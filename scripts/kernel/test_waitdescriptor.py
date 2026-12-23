"""Linux pidfd differential and coordinated proof mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
static int blocked(int *writer) {
    int p[2];
    if (pipe(p)) return -1;
    int child = fork();
    if (!child) {
        char b;
        close(p[1]);
        read(p[0], &b, 1);
        _exit(42);
    }
    close(p[0]);
    *writer = p[1];
    return child;
}
static long observe(int fd, siginfo_t *info, int options) {
    return syscall(247, 3, fd, info, options, NULL);
}
int main(void) {
    siginfo_t info = {0};
    int writer, status;
    ERR(observe(-1, &info, WEXITED), EINVAL);
    ERR(observe(9999, &info, 0), EINVAL);
    ERR(observe(9999, &info, WEXITED), EBADF);
    int self = syscall(434, getpid(), O_NONBLOCK);
    CHECK(self >= 0);
    ERR(observe(self, &info, WEXITED), ECHILD);
    int pid = blocked(&writer);
    CHECK(pid > 0);
    ERR(observe(writer, &info, WEXITED), EBADF);
    int fd = syscall(434, pid, O_NONBLOCK);
    int alias = dup(fd);
    int blocking = syscall(434, pid, 0);
    CHECK(fd >= 0 && alias >= 0 && blocking >= 0);
    CHECK(close(fd) == 0);
    ERR(observe(fd, &info, WEXITED), EBADF);
    ERR(observe(alias, &info, WEXITED), EAGAIN);
    info.si_pid = 123;
    CHECK(observe(alias, &info, WEXITED|WNOHANG) == 0 && info.si_pid == 0);
    CHECK(close(writer) == 0);
    CHECK(observe(blocking, &info, WEXITED|WNOWAIT) == 0);
    CHECK(info.si_pid == pid && info.si_signo == SIGCHLD && info.si_code == CLD_EXITED && info.si_status == 42);
    CHECK(observe(alias, &info, WEXITED|WNOWAIT|WNOHANG) == 0 && info.si_pid == pid);
    CHECK(observe(alias, &info, WEXITED) == 0 && info.si_status == 42);
    ERR(observe(blocking, &info, WEXITED), ECHILD);
    ERR(waitpid(pid, &status, WNOHANG), ECHILD);
    pid = blocked(&writer);
    CHECK(pid > 0);
    ERR(observe(alias, &info, WEXITED), ECHILD);
    fd = syscall(434, pid, 0);
    CHECK(fd >= 0 && kill(pid, SIGKILL) == 0);
    CHECK(observe(fd, &info, WEXITED|WNOWAIT) == 0);
    CHECK(info.si_pid == pid && info.si_code == CLD_KILLED && info.si_status == SIGKILL);
    CHECK(waitpid(pid, &status, 0) == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL);
    ERR(observe(fd, &info, WEXITED|WNOHANG), ECHILD);
    puts("waitid live zombie reaped stale ok");
    return 0;
}
'''


class WaitDescriptor(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'pidfd'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=15)
        self.assertEqual(native, b'waitid live zombie reaped stale ok\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/pidfd', binary, '--', '/pidfd'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'Wait', 'WaitFlow', 'WaitLaw', 'Frame', 'Words', 'Samples', 'Charges', 'Logic'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Wait.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, old, new, before, after in (
            ('ArchFlow_waitCall_descriptor', 'mask != 13', 'mask != 12', None, None),
            ('WaitExhaustion', 'mask = opts & 2048', 'mask = opts & 1024', 'band opts (lit 0x800)', 'band opts (lit 0x400)'),
            ('WaitExhaustion', 'if seen == 0', 'if seen == 1', 'eq seen z', 'eq seen one'),
            ('WaitAdmission', 'mask != 13', 'mask != 12', 'eq kind (lit 0xd)', 'eq kind (lit 0xc)'),
            ('WaitAdmission', 'mask = mask & 2048', 'mask = mask & 1024', 'band flags (lit 0x800)', 'band flags (lit 0x400)'),
            ('WaitAdmission', 'target = load64 child 8', 'target = load64 child 16', 'read64 d (lit 0x8)', 'read64 d (lit 0x10)'),
            ('WaitRelease', 'opts & 0x1000000', 'opts & 0x2000000', 'band opts (lit 0x1000000)', 'band opts (lit 0x2000000)'),
            ('WaitRelease', 'store64 child 0', 'store64 child 1', 'write64 child z z done', 'write64 child z (lit 0x1) done'),
        ):
            with self.subTest(mutation=new):
                profile.write_bytes(pinned)
                for module, a, b in (('Wait.form', old, new), ('WaitFlow.form', before, after)):
                    text = (HERE / module).read_text()
                    if a:
                        self.assertEqual(text.count(a), 1)
                        text = text.replace(a, b)
                    (self.cwd / module).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Wait [0-9a-f]{64}$',
                                         b'module Wait ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
