"""Linux proc windows, replacement, fork isolation and proof mutations."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#include <errno.h>
#include <stdio.h>
#include <fcntl.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static int exact(const char *path, const void *data, size_t size) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return 0;
    unsigned char buf[17];
    size_t i = 0;
    ssize_t n;
    while ((n = read(fd, buf, sizeof buf)) > 0) {
        if ((size_t)n > size - i || memcmp(buf, (const char *)data + i, n)) break;
        i += n;
    }
    close(fd);
    return !n && i == size;
}
static unsigned long saved[128];
static size_t bytes;
static int snapshot(int final, int changed) {
    const char *args = changed ? "Child\0\0tail" : "child\0\0tail";
    return exact("/proc/self/cmdline", final ? "done" : args, final ? 5 : sizeof "child\0\0tail") &&
           exact("/proc/self/environ", changed ? "A=2\0B=" : "A=1\0B=", final ? 0 : sizeof "A=1\0B=") &&
           exact("/proc/self/auxv", saved, bytes);
}
int main(int argc, char **argv, char **env) {
    if (argc == 2) {
        char *args[] = {"child", "", "tail", NULL};
        char *vars[] = {"A=1", "B=", NULL};
        execve(argv[1], args, vars);
        return 1;
    }
    int final = argc == 1;
    if ((!final && argc != 3) || (final && env[0])) return 2;
    char **end = env;
    while (*end) ++end;
    unsigned long *aux = (unsigned long *)(end+1);
    int page = 0;
    for (int i = 0; i < 128; i += 2) {
        saved[i] = aux[i]; saved[i+1] = aux[i+1];
        if (!aux[i]) { bytes = (i+2)*sizeof(long); break; }
        if (aux[i] == 6 && aux[i+1] == 4096) page = 1;
    }
    if (!bytes || !page || !snapshot(final, 0)) return 3;
    if (final) return 0;
    // Saved auxv, unlike the string windows, must not alias user bytes.
    ((volatile unsigned long *)aux)[1] ^= 1;
    pid_t pid = fork();
    if (pid < 0) return 4;
    if (!pid) {
        argv[0][0] = 'C'; env[0][2] = '2';
        if (!snapshot(0, 1)) _exit(5);
        char *args[] = {"done", NULL}, *vars[] = {NULL};
        execve("/no-such-window-probe", args, vars);
        if (errno != ENOENT || !snapshot(0, 1)) _exit(6);
        execve("./window", args, vars);
        _exit(7);
    }
    int status;
    if (waitpid(pid, &status, 0) != pid || status || !snapshot(0, 0)) return 8;
    puts("proc-window-ok");
    return 0;
}
'''


class ProcWindow(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'window'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary, binary], cwd=self.cwd, timeout=30)
        self.assertEqual(output, b'proc-window-ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, output = self.native()
        result = subprocess.run([KERNEL, '--tcg', '--report', '--memory', '256',
                                 '--elf', '/window', binary, '--', '/window', '/window'],
                                cwd=self.cwd, capture_output=True, timeout=60)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n' + output + b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_admission(self):
        from test_machine import FormApplications
        for module, obligation, old, new, *plan in (
            ('Stack', 'ArchFlow_buildStack', 'store64 slot envStart 8', 'store64 slot cursor 8'),
            ('Task', 'ArchFlow_taskFrame', 'call procCapture', 'call procCapture\ncall procCapture'),
            ('ProcWindow', 'ArchFlow_procArgs', 'stop = load64 g 1200', 'stop = load64 g 1208'),
            ('ProcWindow', 'WindowSnapshot', 'dst p 24', 'dst p 32',
             'pending (lit 0x18) (fun (a', 'pending (lit 0x20) (fun (a'),
            ('ProcWindow', 'WindowSnapshot', 'dst src 256', 'dst src 264',
             'src (lit 0x100)', 'src (lit 0x108)'),
            ('ProcWindow', 'WindowReadable', '0x7fffffedffe0', '0x7fffffedffdf',
             '0x7fffffedffe0', '0x7fffffedffdf'),
            ('ProcWindow', 'WindowReadable', '0x7fffffefffe0', '0x7ffffff00000',
             '0x7fffffefffe0', '0x7ffffff00000'),
            ('ProcWindow', 'WindowReadable', 'if ok != 1', 'if ok != 0',
             'eq ok (lit 0x1)', 'eq ok (lit 0x0)'),
        ):
            with self.subTest(change=old):
                base = FormApplications._valid_frame(self, module)
                for suffix, a, b in [('', old, new)] + ([('Flow', *plan)] if plan else []):
                    path = self.cwd / (module + suffix + '.form')
                    text = path.read_text()
                    self.assertEqual(text.count(a), 1)
                    path.write_text(text.replace(a, b))
                FormApplications._assert_repinned_rejected(self, base, obligation.encode())
