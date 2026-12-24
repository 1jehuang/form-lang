"""Private one-shot stream activation without a system manager."""
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, archive, base_tree

CASES = [('good', b'exec:pong'), ('wrong', b'exec:wrong PID rejected\n')]
PROBE = r'''
#include <errno.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
static pid_t worker;
#define CHECK(x) do { if (!(x)) { \
    if (worker > 0) { kill(worker, SIGKILL); waitpid(worker, NULL, 0); } \
    fprintf(stderr, "failed: %s\n", #x); exit(1); } } while (0)

static int valid(void) {
    char pid[32];
    snprintf(pid, sizeof pid, "%d", getpid());
    return getenv("LISTEN_PID") && !strcmp(getenv("LISTEN_PID"), pid)
        && getenv("LISTEN_FDS") && !strcmp(getenv("LISTEN_FDS"), "1");
}

static int serve(const char *path, int wrong) {
    struct sockaddr_un addr = {0};
    socklen_t size = sizeof addr, len = sizeof(int);
    int type = 0, listening = 0;
    CHECK(valid());
    CHECK(write(1, "exec:", 5) == 5);
    CHECK(!getsockname(3, (struct sockaddr *)&addr, &size) && addr.sun_family == AF_UNIX);
    CHECK(!strncmp(addr.sun_path, path, sizeof addr.sun_path));
    CHECK(!getsockopt(3, SOL_SOCKET, SO_TYPE, &type, &len) && type == SOCK_STREAM);
    CHECK(!getsockopt(3, SOL_SOCKET, SO_ACCEPTCONN, &listening, &len) && listening);
    struct pollfd pending = {3, POLLIN, 0};
    CHECK(poll(&pending, 1, 0) == 1 && (pending.revents & POLLIN));
    if (wrong) CHECK(!setenv("LISTEN_PID", "0", 1));
    if (!valid()) return 42;
    int peer = accept(3, NULL, NULL);
    char request[4];
    CHECK(peer >= 0 && recv(peer, request, 4, MSG_WAITALL) == 4);
    CHECK(!memcmp(request, "ping", 4));
    request[1] = 'o';
    CHECK(write(peer, request, 4) == 4 && !close(peer));
    return 0;
}

int main(int argc, char **argv) {
    CHECK(argc == 3 || argc == 4);
    int wrong = !strcmp(argv[2], "wrong");
    if (argc == 4) return serve(argv[1], wrong);
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    CHECK(strlen(argv[1]) < sizeof addr.sun_path);
    strcpy(addr.sun_path, argv[1]);
    worker = fork();
    CHECK(worker >= 0);
    if (!worker) {
        char *env[] = {"SYSTEMD_LOG_LEVEL=err", "LC_ALL=C", NULL};
        char *args[] = {"/usr/bin/systemd-socket-activate", "-l", argv[1], "--",
                        argv[0], argv[1], argv[2], "serve", NULL};
        execve(args[0], args, env);
        _exit(127);
    }
    int fd, status;
    for (;;) {
        fd = socket(AF_UNIX, SOCK_STREAM, 0);
        CHECK(fd >= 0);
        if (!connect(fd, (struct sockaddr *)&addr, sizeof addr)) break;
        CHECK(errno == ENOENT || errno == ECONNREFUSED);
        CHECK(!close(fd));
        pid_t done = waitpid(worker, &status, WNOHANG);
        if (done > 0) worker = 0;
        CHECK(done == 0);
        sched_yield();
    }
    char reply[5];
    if (!wrong) {
        CHECK(send(fd, "ping", 4, MSG_NOSIGNAL) == 4);
        CHECK(recv(fd, reply, 5, MSG_WAITALL) == 4 && !memcmp(reply, "pong", 4));
    }
    CHECK(waitpid(worker, &status, 0) == worker);
    worker = 0;
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == (wrong ? 42 : 0));
    if (wrong) {
        ssize_t n = read(fd, reply, sizeof reply);
        CHECK(n == 0 || (n < 0 && errno == ECONNRESET));
        puts("wrong PID rejected");
    } else CHECK(write(1, reply, 4) == 4);
    CHECK(!close(fd) && !unlink(argv[1]));
    return 0;
}
'''


class SocketActivation(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.root = self.base / 'root'
        self.root.mkdir()
        self.exe = self.root / 'init'
        subprocess.run(['cc', '-Wall', '-Werror', '-O2', '-x', 'c', '-', '-o', self.exe],
                       env=dict(ENV, TMPDIR=str(self.base)), cwd=self.base, timeout=30,
                       input=PROBE.encode(), check=True)

    def test_native(self):
        for mode, expected in CASES:
            with subprocess.Popen([self.exe, self.base / 's', mode], env=ENV, cwd=self.base,
                                  start_new_session=True, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
                try:
                    out, err = proc.communicate(timeout=10)
                except BaseException:
                    os.killpg(proc.pid, signal.SIGKILL)
                    raise
                self.assertEqual((proc.returncode, out, err), (0, expected, b''))

    def test_boot(self):
        base_tree(self.root, ('systemd-socket-activate',))
        image = self.base / 'activation.cpio'
        archive(self.root, image)
        for mode, expected in CASES:
            result = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '512',
                                     '--initramfs', image, '--', '/init', '/tmp/s', mode],
                                    cwd=self.base, env=ENV, input=b'', capture_output=True,
                                    timeout=600)
            self.assertEqual((result.returncode, result.stdout, result.stderr),
                             (0, BANNER + expected + b'\nForm Kernel: exit 0x0 \n', b''))


if __name__ == '__main__':
    unittest.main()
