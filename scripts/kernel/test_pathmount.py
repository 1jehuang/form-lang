"""Compare openat2 mount transitions with the host's existing procfs."""
from pathlib import Path
import subprocess
import tempfile
import unittest


PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>
enum { X = 1, NO_LINK = 4, BELOW = 8, ROOT = 16 };
#define CHECK(expr) do { if (!(expr)) return __LINE__; } while (0)
static void probe(const char *label, int dir, const char *path, int flags, int scope) {
    unsigned long how[] = {flags, flags & O_CREAT ? 0600 : 0, scope};
    int fd = syscall(437, dir, path, how, sizeof how);
    int error = fd < 0 ? errno : close(fd) ? -1 : 0;
    printf("%s %d\n", label, error);
}
int main(int argc, char **argv) {
    CHECK(argc == 2 && argv[1][0] == '/');
    int root = open("/", O_PATH|O_DIRECTORY);
    int proc = open("/proc", O_PATH|O_DIRECTORY);
    int tmp = open(argv[1], O_PATH|O_DIRECTORY);
    CHECK(root >= 0 && proc >= 0 && tmp >= 0);
    CHECK(!symlinkat("/proc", tmp, "pm-link"));
    CHECK(!symlinkat(".", tmp, "pm-local"));
    probe("plain", root, "proc", O_PATH|O_NOFOLLOW, 0);
    probe("mount", root, "/proc", O_PATH|O_NOFOLLOW, X);
    probe("down", root, "proc/self/status", O_RDONLY, X);
    // Host /tmp can itself be mounted. Isolate the proc round trip too.
    probe("roundtrip", root, "/proc/..", O_PATH, X);
    probe("back", root, "/proc/../tmp", O_PATH, X);
    probe("up", proc, "..", O_PATH, X);
    probe("reenter", proc, "../proc", O_PATH, X);
    probe("absolute", proc, "/", O_PATH, X);
    probe("absolute-proc", proc, "/proc", O_PATH, X);
    probe("local", tmp, ".", O_PATH, X|NO_LINK);
    probe("status", proc, "self/status", O_RDONLY, X);
    probe("below", proc, "self/status", O_RDONLY, X|BELOW);
    probe("below-down", root, "proc", O_PATH, X|BELOW);
    probe("below-up", proc, "..", O_PATH, X|BELOW);
    probe("below-absolute", root, "/", O_PATH, X|BELOW);
    probe("root-down", root, "/proc", O_PATH, X|ROOT);
    probe("root-local", proc, "/self/status", O_RDONLY, X|ROOT);
    probe("clamp", proc, "../self/status", O_RDONLY, X|ROOT);
    probe("direct-no-link", root, "proc/self/status", O_PATH, X|NO_LINK);
    probe("alias", tmp, "pm-link/self/status", O_RDONLY, X);
    probe("alias-no-link", tmp, "pm-link/self/status", O_PATH, X|NO_LINK);
    probe("alias-handle", tmp, "pm-link", O_PATH|O_NOFOLLOW, X|NO_LINK);
    probe("relative-link", tmp, "pm-local", O_PATH, X|BELOW);
    char path[4096];
    int n = snprintf(path, sizeof path, "..%s/pm-new", argv[1]);
    CHECK(n > 0 && n < (int)sizeof path);
    probe("create", proc, path, O_CREAT|O_EXCL|O_WRONLY, X);
    probe("absent", tmp, "pm-new", O_PATH, 0);
    probe("create-local", tmp, "pm-new", O_CREAT|O_EXCL|O_WRONLY, X);
    CHECK(!close(tmp) && !close(proc) && !close(root));
    return 0;
}
'''

# Linux x86-64: 18 EXDEV, 40 ELOOP, 2 ENOENT. Zero denotes a closed fd.
EXPECTED = '''plain 0
mount 18
down 18
roundtrip 18
back 18
up 18
reenter 18
absolute 0
absolute-proc 18
local 0
status 0
below 0
below-down 18
below-up 18
below-absolute 18
root-down 18
root-local 0
clamp 0
direct-no-link 18
alias 18
alias-no-link 40
alias-handle 0
relative-link 0
create 18
absent 2
create-local 0
'''


class PathMount(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        cwd = Path(tmp.name).resolve()
        binary = cwd / 'probe'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE, text=True, cwd=cwd, check=True, timeout=30)
        output = subprocess.check_output([binary, cwd], text=True, cwd=cwd, timeout=15)
        self.assertEqual(output, EXPECTED)
        return binary, output

    def test_native(self):
        _, output = self.native()
        for case in ('down', 'up', 'alias', 'root-down', 'below-down', 'create'):
            with self.subTest(case=case), self.assertRaises(AssertionError):
                self.assertEqual(output.replace(f'\n{case} 18\n', f'\n{case} 0\n'), EXPECTED)

    def test_guest(self):
        import test_machine
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '256']
                app.elf('/probe', binary)
                self.assertEqual(app.launch('/probe', '/tmp'),
                                 test_machine.FormKernel.banner.decode() + output)


if __name__ == '__main__':
    unittest.main()
