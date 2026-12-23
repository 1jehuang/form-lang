"""Unprivileged O_TMPFILE publication through a duplicated descriptor."""
from pathlib import Path
import subprocess
import tempfile
import unittest


PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "line %d: %s (errno %d)\n", __LINE__, #expr, errno); exit(1); \
} } while (0)

static void state(int fd, ino_t inode, nlink_t links, char value) {
    struct stat st;
    char c;
    CHECK(fstat(fd, &st) == 0 && S_ISREG(st.st_mode));
    CHECK(st.st_ino == inode && st.st_nlink == links && st.st_size == 1);
    CHECK(pread(fd, &c, 1, 0) == 1 && c == value);
}

static int publish(int fd, int dir, const char *name) {
    return linkat(fd, "", dir, name, AT_EMPTY_PATH) == 0 ? 0 : -errno;
}

int main(int argc, char **argv) {
    struct stat st;
    CHECK(argc == 2);
    int dir = open(argv[1], O_RDONLY | O_DIRECTORY);
    CHECK(dir >= 0);
    int fd = openat(dir, ".", O_TMPFILE | O_RDWR, 0600);
    CHECK(fd >= 0 && fstat(fd, &st) == 0 && st.st_nlink == 0);
    ino_t inode = st.st_ino;
    int copy = dup(fd);
    CHECK(copy >= 0 && write(fd, "a", 1) == 1);
    int busy = openat(dir, "first", O_CREAT | O_EXCL | O_RDWR, 0600);
    CHECK(busy >= 0);
    int conflict = publish(fd, dir, "first");
    CHECK(publish(fd, dir, "no-such-dir/not-created") == -ENOENT);
    CHECK(publish(fd, -1, "bad") == -EBADF);
    CHECK(mkdirat(dir, "private", 0700) == 0);
    CHECK(fchmodat(dir, "private", 0500, 0) == 0);
    CHECK(publish(copy, dir, "private/blocked") == -EACCES);
    CHECK(fchmodat(dir, "private", 0700, 0) == 0);
    CHECK(unlinkat(dir, "private", AT_REMOVEDIR) == 0);
    state(copy, inode, 0, 'a');
    CHECK(fstat(busy, &st) == 0 && st.st_ino != inode && st.st_nlink == 1);
    CHECK(unlinkat(dir, "first", 0) == 0 && close(busy) == 0);
    int first = publish(copy, dir, "first");
    CHECK(first == 0);
    int a = openat(dir, "first", O_RDWR);
    state(a, inode, 1, 'a');
    CHECK(pwrite(a, "b", 1, 0) == 1);
    state(fd, inode, 1, 'b');
    int second = publish(fd, dir, "second");
    CHECK(second == 0);
    int b = openat(dir, "second", O_RDWR);
    CHECK(fcntl(b, F_ADD_SEALS, F_SEAL_WRITE) == -1);
    state(b, inode, 2, 'b');
    CHECK(pwrite(copy, "c", 1, 0) == 1);
    state(a, inode, 2, 'c');
    state(b, inode, 2, 'c');
    CHECK(unlinkat(dir, "first", 0) == 0);
    CHECK(publish(b, dir, "third") == 0);
    state(a, inode, 2, 'c');
    CHECK(unlinkat(dir, "third", 0) == 0);
    CHECK(pwrite(b, "d", 1, 0) == 1);
    state(copy, inode, 1, 'd');
    CHECK(unlinkat(dir, "second", 0) == 0);
    state(a, inode, 0, 'd');
    state(fd, inode, 0, 'd');
    int gone = publish(fd, dir, "first");
    int again = publish(copy, dir, "second");
    CHECK(linkat(a, "", dir, "none", AT_EMPTY_PATH | AT_SYMLINK_FOLLOW) == -1 && errno == ENOENT);
    int excl = openat(dir, ".", O_TMPFILE | O_EXCL | O_RDWR, 0600);
    CHECK(excl >= 0);
    int denied = publish(excl, dir, "exclusive");
    CHECK(fcntl(excl, F_SETFL, 0) == 0);
    CHECK(publish(excl, dir, "exclusive") == -ENOENT);
    int mem = memfd_create("private", 0);
    CHECK(mem >= 0);
    int foreign = publish(mem, dir, "memory");
    printf("conflict=%d publish=%d linked=%d gone=%d dup=%d excl=%d memfd=%d\n",
           conflict, first, second, gone, again, denied, foreign);
    const char *names[] = {"first", "second", "exclusive", "memory"};
    for (int i = 0; i < 4; i++)
        CHECK(fstatat(dir, names[i], &st, 0) == -1 && errno == ENOENT);
    return 0;
}
'''

COMMON = 'conflict=-17 publish=0 linked=0 gone=-2 dup=-2 excl=-2 '
NATIVE = COMMON + 'memfd=-18\n'


class TempPublish(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.binary = self.work / 'temppublish'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', self.binary],
                       input=PROBE, text=True, check=True, timeout=30)

    def native(self):
        result = subprocess.run([self.binary, '.'], cwd=self.work, capture_output=True,
                                text=True, timeout=15)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout, NATIVE)
        return result.stdout

    def test_native(self):
        self.native()

    def test_bad_output(self):
        actual = self.native()
        with self.assertRaises(AssertionError):
            self.assertEqual(actual, NATIVE.replace('gone=-2', 'gone=0'))

    def test_guest(self):
        import test_machine
        expected = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf('/temppublish', self.binary)
                self.assertEqual(app.launch('/temppublish', '/tmp'),
                                 test_machine.FormKernel.banner.decode() + expected)


if __name__ == '__main__':
    unittest.main()
