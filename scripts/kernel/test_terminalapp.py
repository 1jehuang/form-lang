"""Drive unmodified interactive Bash over a private Unix98 PTY."""
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
BASH = '/usr/bin/bash'
COMMAND = b"[[ -t 0 && -t 1 && -t 2 ]] && printf 'pty:%d\\n' $((6*7))"
RESULT = b'pty:42'
EXPECTED = b'form> ' + COMMAND + b'\r\n' + RESULT + b'\r\nform> exit 17\r\nexit\r\n'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pty.h>
#include <signal.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static long now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) _exit(90);
    return t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static int reap(pid_t pid, long until) {
    while (now() < until) {
        int status;
        pid_t r = waitpid(pid, &status, WNOHANG);
        if (r == pid) return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
        if (r < 0 && errno != EINTR) break;
        poll(NULL, 0, 5);
    }
    return -1;
}

int main(void) {
    int m, s;
    struct winsize size = {.ws_row=24, .ws_col=100};
    if (openpty(&m, &s, NULL, NULL, &size) || m < 3 || s < 3) return 1;
    if (fcntl(m, F_SETFL, O_NONBLOCK)) return 2;
    pid_t pid = fork();
    if (pid < 0) return 3;
    if (!pid) {
        close(m);
        if (setsid() < 0 || ioctl(s, TIOCSCTTY, 0)) _exit(4);
        for (int i=0; i<3; i++) if (dup2(s, i) != i) _exit(5);
        close(s);
        char *argv[] = {"bash", "--noprofile", "--norc", "-i", NULL};
        char *env[] = {"HOME=/nonexistent", "HISTFILE=", "INPUTRC=/dev/null",
                       "PATH=/usr/bin", "TERM=dumb", "LC_ALL=C", "PS1=form> ", NULL};
        execve("/usr/bin/bash", argv, env);
        _exit(6);
    }
    close(s);
    const char *lines[] = {"@COMMAND@\n", "exit 17\n"};
    const char prompt[] = "form> ";
    char buf[4096];
    size_t n = 0;
    int phase = 0;
    long until = now() + 20000;
    while (n < sizeof buf) {
        long left = until - now();
        if (left <= 0) break;
        struct pollfd p = {.fd=m, .events=POLLIN};
        int ready = poll(&p, 1, left);
        if (ready < 0 && errno == EINTR) continue;
        if (ready <= 0) break;
        ssize_t got = read(m, buf+n, sizeof buf-n);
        if (got < 0 && (errno == EINTR || errno == EAGAIN)) continue;
        if (got == 0 || (got < 0 && errno == EIO)) {
            close(m);
            if (write(1, buf, n) != (ssize_t)n) return 7;
            return reap(pid, until) == 17 && phase == 2 ? 0 : 8;
        }
        if (got < 0) break;
        n += got;
        if (phase < 2 && n >= sizeof prompt-1 &&
            !memcmp(buf+n-(sizeof prompt-1), prompt, sizeof prompt-1)) {
            const char *line = lines[phase++];
            if (write(m, line, strlen(line)) != (ssize_t)strlen(line)) break;
        }
    }
    kill(pid, SIGKILL);
    close(m);
    reap(pid, now()+1000);
    if (write(1, buf, n) < 0) return 7;
    return 9;
}
'''.replace('@COMMAND@', COMMAND.decode().replace('\\', '\\\\'))


class TerminalApp(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'terminalapp'
        subprocess.run(['cc', '-static', '-O2', '-Wall', '-x', 'c', '-', '-o', binary, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        p = subprocess.run([binary], cwd=tmp.name, stdin=subprocess.DEVNULL,
                           capture_output=True, timeout=30)
        self.assertEqual((p.returncode, p.stderr), (0, b''), p.stdout)
        self.assertNotIn(RESULT, COMMAND)
        self.assertEqual(p.stdout, EXPECTED)
        return binary, p.stdout

    def test_native_control(self):
        _, transcript = self.native()
        with self.assertRaises(AssertionError):
            self.assertEqual(transcript.replace(RESULT, b'pty:43'), EXPECTED)

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                p = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--wall-ms', '45000', '--elf', '/terminalapp', binary,
                                    '--elf', BASH, BASH, '--', '/terminalapp'],
                                   cwd=binary.parent, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=55)
                self.assertEqual((p.returncode, p.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), p.stderr)


if __name__ == '__main__':
    unittest.main()
