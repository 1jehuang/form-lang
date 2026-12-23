"""Real unnamed regular files: glibc tmpfile, zero links and description lifetime."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(p) do { if (!(p)) { perror(#p); return __LINE__; } } while (0)
int main(int argc, char **argv) {
    CHECK(argc == 2 && !chdir(argv[1]));
    umask(0027);
    CHECK(!mkdir("scratch", 0700));
    int d = open("scratch", O_DIRECTORY | O_RDONLY);
    CHECK(d >= 0);
    int a = openat(d, ".", O_TMPFILE | O_RDWR | O_CLOEXEC, 0666);
    CHECK(a >= 0 && fcntl(a, F_GETFD) == FD_CLOEXEC);
    struct stat st, other;
    CHECK(!fstat(a, &st) && S_ISREG(st.st_mode) && (st.st_mode & 0777) == 0640);
    CHECK(!st.st_nlink && st.st_size == 0);
    FILE *file = tmpfile();
    CHECK(file && !fstat(fileno(file), &other) && !other.st_nlink);
    int flags = fcntl(fileno(file), F_GETFL);
    CHECK(flags >= 0 && (flags & O_TMPFILE) == O_TMPFILE);
    CHECK(st.st_dev != other.st_dev || st.st_ino != other.st_ino);
    CHECK(fputs("A", file) >= 0 && !fseek(file, 0, SEEK_SET) && fgetc(file) == 'A');
    CHECK(linkat(fileno(file), "", d, "alias", AT_EMPTY_PATH) == -1);
    CHECK(!fclose(file) && !close(d));
    /* There is no hidden name to remove. Removing the parent neither
       destroys the open file nor makes a later lookup succeed. */
    CHECK(!rmdir("scratch"));
    CHECK(!ftruncate(a, 4096));
    char *page = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, a, 0);
    CHECK(page != MAP_FAILED && page[0] == 0 && page[4095] == 0);
    page[0] = 'X';
    int b = dup(a);
    CHECK(b >= 0 && !close(a));
    int child = fork();
    CHECK(child >= 0);
    if (child == 0) {
        char first;
        if (read(b, &first, 1) != 1 || first != 'X') _exit(21);
        page[1] = 'Y';
        _exit(17);
    }
    int status;
    CHECK(waitpid(child, &status, 0) == child && WIFEXITED(status) && WEXITSTATUS(status) == 17);
    char next;
    CHECK(read(b, &next, 1) == 1 && next == 'Y');
    CHECK(!close(b) && page[0] == 'X' && page[1] == 'Y');
    CHECK(!munmap(page, 4096));
    puts("zero links, umask, tmpfile, shared offset and shared mapping");
    return 0;
}
'''


class Unnamed(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.program = self.cwd / 'unnamed'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', self.program],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)

    def run_probe(self, *args):
        result = subprocess.run(args, cwd=self.cwd, capture_output=True,
                                stdin=subprocess.DEVNULL, timeout=45)
        self.assertEqual((result.returncode, result.stderr), (0, b''), result)
        return result.stdout

    def test_native(self):
        self.assertEqual(self.run_probe(self.program, self.cwd),
                         b'zero links, umask, tmpfile, shared offset and shared mapping\n')

    def test_guest(self):
        native = self.run_probe(self.program, self.cwd)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                data = self.run_probe(KERNEL, backend, '--memory', '256', '--elf',
                                      '/unnamed', self.program, '--', '/unnamed', '/tmp')
                self.assertEqual(data, native)


if __name__ == '__main__':
    unittest.main()
