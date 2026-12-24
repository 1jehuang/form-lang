"""Drive unmodified interactive nano over a private Unix98 PTY."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
NANO = '/usr/bin/nano'
TERMINFO = '/usr/share/terminfo/x/xterm'
EXPECTED = 'café: original\n'.encode()
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pty.h>
#include <signal.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc < 2 || chdir(argv[1])) return 1;
    char home[4096] = "HOME=";
    if (strlen(argv[1]) >= sizeof home-5) return 2;
    strcpy(home+5, argv[1]);
    int f = open("note.txt", O_CREAT|O_EXCL|O_WRONLY, 0600);
    if (f < 0 || write(f, "original\n", 9) != 9 || close(f)) return 3;
    int m, s;
    struct winsize size = {.ws_row=24, .ws_col=100};
    if (openpty(&m, &s, NULL, NULL, &size) || m < 3 || s < 3) return 1;
    pid_t pid = fork();
    if (pid < 0) return 3;
    if (!pid) {
        close(m);
        if (setsid() < 0 || ioctl(s, TIOCSCTTY, 0)) _exit(4);
        for (int i=0; i<3; i++) if (dup2(s, i) != i) _exit(5);
        close(s);
        char *args[] = {"nano", "-I", "note.txt", NULL};
        char *env[] = {home, "PATH=/usr/bin", "TERM=xterm", "LC_ALL=C.UTF-8", NULL};
        execve("/usr/bin/nano", args, env);
        _exit(8);
    }
    close(s);
    alarm(20);
    char screen[65536];
    size_t n = 0;
    int sent = 0, status;
    while (n < sizeof screen) {
        ssize_t r = read(m, screen+n, sizeof screen-n);
        if (r < 0 && errno == EINTR) continue;
        if (!r || (r < 0 && errno == EIO)) break;
        if (r < 0) goto fail;
        n += r;
        if (!sent && memmem(screen,n,"original",8) && memmem(screen,n,"Exit",4)) {
            // Insert at the initial cursor, Ctrl-S save, Ctrl-X quit.
            const char *keys = argc == 2 ? "café: \023\030" : "cafe: \023\030";
            if (write(m, keys, strlen(keys)) != (ssize_t)strlen(keys)) goto fail;
            sent = 1;
        }
    }
    if (!sent || n == sizeof screen) goto fail;
    close(m);
    if (waitpid(pid,&status,0) != pid || !WIFEXITED(status) || WEXITSTATUS(status)) return 9;
    f = open("note.txt", O_RDONLY);
    if (f < 0) return 10;
    for (;;) {
        ssize_t r = read(f, screen, sizeof screen);
        if (!r) return close(f) != 0;
        if (r < 0 || write(1,screen,r) != r) return 11;
    }
fail:
    kill(pid,SIGKILL);
    close(m);
    waitpid(pid,NULL,0);
    return 12;
}
'''


class EditorPty(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.binary = self.root / 'editorpty'
        self.env = dict(PATH='/usr/bin', TERM='xterm', HOME=tmp.name, TMPDIR=tmp.name,
                        LC_ALL='C.UTF-8')
        subprocess.run(['cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-',
                        '-o', self.binary, '-lutil'], input=PROBE.encode(), check=True,
                       cwd=self.root, env=self.env, timeout=30)

    def test_native_control(self):
        for name, extra in [('positive', []), ('negative', ['ascii'])]:
            with self.subTest(name=name):
                home = self.root / name
                home.mkdir()
                p = subprocess.run([self.binary, home, *extra], cwd=home, env=self.env,
                                   stdin=subprocess.DEVNULL, capture_output=True, timeout=25)
                self.assertEqual((p.returncode, p.stderr), (0, b''))
                self.assertEqual(p.stdout, (home / 'note.txt').read_bytes())
                if extra:
                    self.assertEqual(p.stdout, b'cafe: original\n')
                    self.assertNotEqual(p.stdout, EXPECTED)
                else:
                    self.assertEqual(p.stdout, EXPECTED)

    def test_linux_abi(self):
        args = [KERNEL, '--kvm', '--report', '--memory', '256', '--wall-ms', '45000',
                '--elf', '/editorpty', self.binary, '--elf', NANO, NANO,
                '--file', TERMINFO, TERMINFO]
        for path in sorted(Path('/usr/lib/locale/C.utf8').rglob('*')):
            if path.is_file():
                args.extend(['--file', path, path])
        p = subprocess.run([*args, '--', '/editorpty', '/tmp'], cwd=self.root, env=self.env,
                           stdin=subprocess.DEVNULL, capture_output=True, timeout=55)
        self.assertEqual((p.returncode, p.stdout),
                         (0, b'Form Kernel: x86_64\n' + EXPECTED +
                          b'\nForm Kernel: exit 0x0 \n'), p.stderr)


if __name__ == '__main__':
    unittest.main()
