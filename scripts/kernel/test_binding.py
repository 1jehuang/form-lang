"""One file identity, many directory entries; snapshots cannot silently split it."""
import subprocess
import unittest

import test_machine


PROBE = r'''
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>
#define REQUIRE(e) do { if (!(e)) return __LINE__; } while (0)
static int same(int fd, const char *name, unsigned n) {
    struct stat a, b;
    return !fstat(fd, &a) && !stat(name, &b) && a.st_ino == b.st_ino &&
           a.st_nlink == n && b.st_nlink == n;
}
static int blocked(const char *a, const char *b) {
    return rename(a, b) == -1 && errno == EOPNOTSUPP;
}
int main(int argc, char **argv) {
    if (argc > 1) REQUIRE(!chdir("/tmp"));
    REQUIRE(!mkdir("one", 0700) && !mkdir("two", 0700));
    int a = open("one/src", O_CREAT|O_RDWR, 0600);
    int b = open("two/other", O_CREAT|O_RDWR, 0600);
    REQUIRE(a >= 0 && b >= 0 && write(a, "A", 1) == 1 && write(b, "B", 1) == 1);
    REQUIRE(!link("one/src", "two/alias"));
    REQUIRE(!link("two/alias", "two/more"));
    REQUIRE(!rename("two/alias", "one/src"));
    REQUIRE(same(a, "one/src", 3) && same(a, "two/alias", 3));
    if (argc > 1) {
        REQUIRE(blocked("two/alias", "/persist/test"));
        REQUIRE(blocked("one/src", "/persist/test"));
        REQUIRE(blocked("two", "/persist/test"));
        REQUIRE(blocked("one", "/persist/test"));
        REQUIRE(access("/persist/test", F_OK) < 0 && errno == ENOENT);
        REQUIRE(same(a, "two/more", 3) && same(b, "two/other", 1));
    }
    REQUIRE(!rename("two/other", "two/more"));
    REQUIRE(same(b, "two/more", 1) && same(a, "one/src", 2));
    REQUIRE(!unlink("one/src") && same(a, "two/alias", 1));
    REQUIRE(!link("two/alias", "one/src") && !unlink("two/alias"));
    REQUIRE(!rename("one", "three") && same(a, "three/src", 1));
    struct stat st;
    REQUIRE(!unlink("three/src") && !fstat(a, &st) && st.st_nlink == 0);
    char x;
    REQUIRE(pread(a, &x, 1, 0) == 1 && x == 'A');
    REQUIRE(pread(b, &x, 1, 0) == 1 && x == 'B');
    puts("distinct bindings, stable inodes");
    return 0;
}
'''


class Binding(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_repinned(self):
        baseline = self._valid_frame('Names')
        cases = [
            ('bindingChecked', 'entry = load64 entry 8', 'entry = load64 entry 16',
             'read64 entry (lit 0x8) ret', 'read64 entry (lit 0x10) ret'),
            ('linkDropChecked', 'store64 meta n 56', 'store64 meta n 48',
             'store meta (lit 0x38) (sat n', 'store meta (lit 0x30) (sat n'),
            ('linkDropChecked', 'n = n - 1\nstore64 meta', 'n = n - 2\nstore64 meta',
             'store meta (lit 0x38) (sat n (lit 0x1)', 'store meta (lit 0x38) (sat n (lit 0x2)'),
            ('linkVolumeChecked', 'if count == 0 goto ordinary', 'if count == 1 goto ordinary',
             'eq n (lit 0x0) normal blocked', 'eq n (lit 0x1) normal blocked'),
            ('linkVolumeChecked', 'hit = call nsSocketBlocked entry dest',
             'hit = call nsSocketBlocked entry entry', 'socket entry dest ret', 'socket entry entry ret'),
        ]
        files = [self.cwd / (name + '.form') for name in ('Names', 'NamespaceFlow', 'Architecture')]
        saved = [file.read_text() for file in files]
        for law, before, after, old, new in cases:
            with self.subTest(law=law, change=before):
                try:
                    for file, content, src, dst in zip(files, saved, [before, old], [after, new]):
                        self.assertEqual(content.count(src), 1)
                        file.write_text(content.replace(src, dst))
                    self._assert_repinned_rejected(baseline, law.encode())
                finally:
                    for file, content in zip(files, saved):
                        file.write_text(content)

    def test_mounted(self):
        binary = self.cwd / 'binding'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        expected = subprocess.check_output([binary], cwd=self.cwd, timeout=10)
        self.assertEqual(expected, b'distinct bindings, stable inodes\n')
        volume = self.cwd / 'store'
        volume.mkdir(mode=0o700)
        guest = subprocess.run([*self.args, '--volume', volume, '--elf', '/binding', binary,
                                '--', '/binding', 'mounted'], cwd=self.cwd, capture_output=True,
                               stdin=subprocess.DEVNULL, timeout=60)
        self.assertEqual((guest.returncode, guest.stdout),
                         (0, b'Form Kernel: x86_64\n' + expected + b'\nForm Kernel: exit 0x0 \n'),
                         guest.stderr)


if __name__ == '__main__':
    unittest.main()
