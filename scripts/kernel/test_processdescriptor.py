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
#include <sys/vfs.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
static long sendfd(int fd, int sig, unsigned flags) {
    return syscall(424, fd, sig, NULL, flags);
}
static int ready(int fd, int ms) {
    struct pollfd p = { fd, POLLIN | POLLRDNORM, 0 };
    return poll(&p, 1, ms) < 0 ? -1 : p.revents;
}
static int blocked(int *writer) {
    int p[2];
    if (pipe(p)) return -1;
    int child = fork();
    if (!child) {
        char b;
        close(p[1]);
        read(p[0], &b, 1);
        _exit(0);
    }
    close(p[0]);
    *writer = p[1];
    return child;
}
int main(void) {
    int writer, status;
    ERR(syscall(434, 0, 0), EINVAL);
    ERR(syscall(434, -1, 0), EINVAL);
    ERR(syscall(434, getpid(), 0x80000000u), EINVAL);
    ERR(sendfd(-1, 0, 0), EBADF);
    int self = syscall(434, getpid(), O_NONBLOCK);
    CHECK(self >= 0 && fcntl(self, F_GETFD) == FD_CLOEXEC);
    CHECK(fcntl(self, F_GETFL) == (O_RDWR | O_NONBLOCK));
    CHECK(sendfd(self, 0, 0) == 0 && ready(self, 0) == 0);
    ERR(sendfd(self, 65, 0), EINVAL);
    ERR(sendfd(self, 0, 0x80000000u), EINVAL);
    int copy = syscall(438, self, self, 0);
    CHECK(copy >= 0 && copy != self && fcntl(copy, F_GETFD) == FD_CLOEXEC);
    CHECK(sendfd(copy, 0, 0) == 0 && close(copy) == 0);
    ERR(syscall(438, self, -1, 0), EBADF);
    ERR(syscall(438, self, self, 1), EINVAL);
    int path = open("/", O_PATH | O_DIRECTORY);
    CHECK(path >= 0);
    int duplicate = syscall(438, self, path, 0);
    CHECK(duplicate >= 0 && close(path) == 0);
    CHECK(fcntl(duplicate, F_GETFD) == FD_CLOEXEC);
    CHECK(fcntl(duplicate, F_GETFL) == (O_PATH | O_DIRECTORY));
    struct statfs fs;
    CHECK(fstatfs(duplicate, &fs) == 0 && fs.f_bsize > 0);
    ERR(read(duplicate, &fs, 1), EBADF);
    CHECK(close(duplicate) == 0);
    int child = blocked(&writer);
    CHECK(child > 0);
    ERR(sendfd(writer, 0, 0), EBADF);
    int fd = syscall(434, child, 0);
    CHECK(fd >= 0 && ready(fd, 0) == 0);
    int alias = dup(fd);
    CHECK(alias >= 0 && close(fd) == 0);
    CHECK(sendfd(alias, 0, 0) == 0 && sendfd(alias, SIGKILL, 0) == 0);
    CHECK(ready(alias, 3000) == (POLLIN | POLLRDNORM));
    CHECK(sendfd(alias, 0, 0) == 0);
    CHECK(waitpid(child, &status, 0) == child && WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL);
    close(writer);
    CHECK(ready(alias, 0) == (POLLIN | POLLRDNORM | POLLHUP));
    ERR(sendfd(alias, 0, 0), ESRCH);
    ERR(syscall(434, child, 0), ESRCH);
    int next = blocked(&writer);
    CHECK(next > 0 && next != child);
    ERR(sendfd(alias, 0, 0), ESRCH);
    CHECK(ready(alias, 0) == (POLLIN | POLLRDNORM | POLLHUP));
    close(writer);
    CHECK(waitpid(next, &status, 0) == next && status == 0);
    CHECK(close(alias) == 0);
    ERR(sendfd(alias, 0, 0), EBADF);
    CHECK(close(self) == 0);
    puts("pidfd live zombie reaped stale ok");
    return 0;
}
'''


class ProcessDescriptor(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'pidfd'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=15)
        self.assertEqual(native, b'pidfd live zombie reaped stale ok\n')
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
        for name in ('Architecture', 'ProcessFD', 'ProcessFDFlow', 'ProcessFDLaw', 'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'ProcessFD.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, old, new, before, after in (
            ('ArchFlow_pdReady', 'return 81', 'return 65', None, None),
            ('PDReadiness', 'return 81', 'return 65', 'ret (lit 0x51)', 'ret (lit 0x41)'),
            ('PDGeneration', 'if value == pid', 'if value == i', 'eq id pid', 'eq id i'),
            ('PDAdmission', 'flags != 2048', 'flags != 2049',
             'eq flags (lit 0x800)', 'eq flags (lit 0x801)'),
            ('PDSignal', 'if sig > 64', 'if sig > 65', 'lt (lit 0x40) sig', 'lt (lit 0x41) sig'),
            ('PDSelf', 'if rc != pid', 'if rc != target', 'eq self pid', 'eq self target'),
            ('PDDispatch', 'if rc != 13', 'if rc != 12', 'eq kind (lit 0xd)', 'eq kind (lit 0xc)'),
            ('PDDispatch', 'if extra != 0', 'if extra != 1', 'eq extra z', 'eq extra (lit 0x1)'),
        ):
            with self.subTest(mutation=new):
                profile.write_bytes(pinned)
                for module, a, b in (('ProcessFD.form', old, new), ('ProcessFDFlow.form', before, after)):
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
                updated, count = re.subn(rb'(?m)^module ProcessFD [0-9a-f]{64}$',
                                         b'module ProcessFD ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
