"""Publication into kernel-reserved paths is rejected; POSIX shm is writable."""
from pathlib import Path
import subprocess
import unittest

import test_machine

PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(t) do { if (!(t)) return __LINE__; } while (0)
int main(int argc, char **argv) {
    char name[64];
    snprintf(name, sizeof name, "/form-shm-%ld", (long)getpid());
    int fd = shm_open(name, O_CREAT|O_RDWR|O_EXCL, 0600);
    CHECK(fd >= 0);
    CHECK(!shm_unlink(name));
    CHECK(ftruncate(fd, 4096) == 0);
    volatile long *p = mmap(0, 4096, PROT_READ|PROT_WRITE, MAP_SHARED, fd, 0);
    CHECK(p != MAP_FAILED && *p == 0);
    *p = 41;
    pid_t child = fork();
    if (child == 0) {
        *p += 1;
        _exit(7);
    }
    int status;
    CHECK(child > 0 && waitpid(child, &status, 0) == child);
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 7 && *p == 42);
    CHECK(!munmap((void *)p, 4096) && !close(fd));
    if (argc == 2) {
        int a = open("/tmp/name", O_CREAT|O_EXCL|O_RDWR, 0600);
        CHECK(a >= 0);
        CHECK(open("/proc/self/fd/255", O_CREAT|O_RDWR, 0600) == -1);
        CHECK(link("/tmp/name", "/proc/self/fd/255") == -1);
        CHECK(symlink("/tmp/name", "/proc/self/fd/255") == -1);
        CHECK(rename("/tmp/name", "/proc/self/fd/255") == -1);
        CHECK(rename("/tmp/name", "/dev/shm-backdoor") == -1);
        CHECK(rename("/tmp/name", "/dev/shm/../shadow") == -1);
        CHECK(access("/tmp/name", F_OK) == 0);
        CHECK(access("/dev/shm-backdoor", F_OK) == -1);
        CHECK(!mkdir("/process", 0700));
        CHECK(!rename("/tmp/name", "/process/file"));
        CHECK(!close(a));
    }
    puts("posix-shm ok");
    return 0;
}
'''


class SpecialPaths(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_repinned(self):
        baseline = self._valid_frame('Names')
        changes = [
            ('if hit == 5 goto deny', 'if hit == 4 goto deny',
             'eq mount (lit 0x5) deny', 'eq mount (lit 0x4) deny'),
            ('hit = load64 p 40', 'hit = load64 p 32',
             'read64 state (lit 0x28) (fun (phase', 'read64 state (lit 0x20) (fun (phase'),
            ('p = addr nsProc\nhit = call nsInside p path', 'p = addr nsProc\nhit = call nsInside path p',
             'member process path (fun (seen', 'member path process (fun (seen'),
            ('p = addr nsShm\nhit = call nsInside p path', 'p = addr nsShm\nhit = call nsInside path p',
             'member shared path (fun (found', 'member path shared (fun (found'),
            ('if hit == 0 goto deny\ngoto allow', 'if hit != 0 goto deny\ngoto allow',
             'eq found z deny allow', 'eq found z allow deny'),
            ('if hit == 6 goto group', 'if hit == 4 goto group',
             'eq mount (lit 0x6) (eq path private', 'eq mount (lit 0x4) (eq path private'),
            ('if path != p goto deny', 'if path == p goto deny',
             'eq path private allow deny', 'eq path private deny allow'),
            ('entry = call pgFind path', 'entry = call pgFind entry',
             'numeric path ret', 'numeric entry ret'),
        ]
        files = [self.cwd / (n + '.form') for n in ('Names', 'NamespaceFlow', 'Architecture')]
        saved = [f.read_text() for f in files]
        for before, after, old, new in changes:
            with self.subTest(code=before):
                try:
                    for f, s, a, b in zip(files, saved, [before, old], [after, new]):
                        self.assertEqual(s.count(a), 1)
                        f.write_text(s.replace(a, b))
                    declaration = b'bindingChecked' if old == 'numeric path ret' else b'reservedChecked'
                    self._assert_repinned_rejected(baseline, declaration)
                finally:
                    for f, s in zip(files, saved):
                        f.write_text(s)

    def test_guest(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=15)
        self.assertEqual(native, b'posix-shm ok\n')
        kernel = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([kernel, backend, '--elf', '/probe', binary,
                                         '--', '/probe', 'check'], cwd=self.cwd,
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout), (0, native), result.stderr)


if __name__ == '__main__':
    unittest.main()
