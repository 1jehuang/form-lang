"""Real libsystemd readiness notification to a private credentialed receiver."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'READY=1\nSTATUS=private receiver\n'
PROBE = r'''
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <systemd/sd-daemon.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); _exit(1); } } while (0)
int main(int argc, char **argv) {
    const char expected[] = "READY=1\nSTATUS=private receiver";
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    CHECK(argc == 2 && argv[1][0] == '/' && strlen(argv[1]) < sizeof addr.sun_path);
    strcpy(addr.sun_path, argv[1]);
    int fd = socket(AF_UNIX, SOCK_DGRAM, 0), one = 1, ack[2], status;
    CHECK(fd >= 0 && !pipe(ack));
    CHECK(!setsockopt(fd, SOL_SOCKET, SO_PASSCRED, &one, sizeof one));
    CHECK(!bind(fd, (struct sockaddr *)&addr, sizeof addr));
    pid_t sender = fork();
    CHECK(sender >= 0);
    if (!sender) {
        char byte;
        CHECK(!close(fd) && !close(ack[1]));
        CHECK(!setenv("NOTIFY_SOCKET", addr.sun_path, 1));
        CHECK(sd_notify(0, "READY=1\nSTATUS=private receiver") == 1);
        CHECK(read(ack[0], &byte, 1) == 1 && byte == 'Y');
        _exit(0);
    }
    CHECK(!close(ack[0]));
    char data[128];
    struct iovec iov = {data, sizeof data};
    union { struct cmsghdr align; char bytes[128]; } control = {0};
    struct msghdr msg = {.msg_iov=&iov, .msg_iovlen=1, .msg_control=control.bytes,
                         .msg_controllen=sizeof control.bytes};
    ssize_t n = recvmsg(fd, &msg, 0);
    CHECK(!unlink(addr.sun_path) && !close(fd));
    int payload = n == sizeof expected - 1 && !memcmp(data, expected, sizeof expected - 1);
    CHECK(!msg.msg_flags && msg.msg_controllen == CMSG_SPACE(sizeof(struct ucred)));
    struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
    CHECK(c && c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_CREDENTIALS);
    struct ucred cred;
    CHECK(c->cmsg_len == CMSG_LEN(sizeof cred) && !CMSG_NXTHDR(&msg, c));
    memcpy(&cred, CMSG_DATA(c), sizeof cred);
    int identity = cred.pid == sender && cred.uid == getuid() && cred.gid == getgid();
    if (!strcmp(argv[1], "/tmp/notifyapp"))
        identity = identity && cred.uid == 1000 && cred.gid == 1000;
    CHECK(write(ack[1], "Y", 1) == 1 && !close(ack[1]));
    CHECK(waitpid(sender, &status, 0) == sender && WIFEXITED(status) && !WEXITSTATUS(status));
    CHECK(payload);
    CHECK(identity);
    CHECK(write(1, data, n) == n && write(1, "\n", 1) == 1);
}
'''


class NotifyApp(unittest.TestCase):
    def build(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.binary = self.cwd / 'notifyapp'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', self.binary,
                        '-lsystemd'], cwd=self.cwd,
                       input=source.encode(), check=True, timeout=30)

    def native(self):
        return subprocess.run([self.binary, self.cwd / 'sock'], cwd=self.cwd, env={},
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=10)

    def test_native(self):
        self.build()
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (0, EXPECTED), result.stderr)

    def test_wrong_message(self):
        self.build(PROBE.replace('sd_notify(0, "READY=1', 'sd_notify(0, "READY=0'))
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (1, b''), result.stderr)
        self.assertIn(b'failed: payload', result.stderr)

    def test_linux_abi(self):
        import test_machine
        self.build()
        native = self.native()
        self.assertEqual((native.returncode, native.stdout), (0, EXPECTED), native.stderr)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.args = [KERNEL, backend, '--report', '--memory', '256']
                test_machine.FormApplications.elf(self, '/notifyapp', self.binary)
                result = subprocess.run([*self.args, '--', '/notifyapp', '/tmp/notifyapp'], cwd=self.cwd,
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native.stdout +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
