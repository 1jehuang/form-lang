"""Linux shared mappings: compare the same executable natively and in each guest."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define CHECK(e) do { if (!(e)) { dprintf(2, "line %d errno %d\n", __LINE__, errno); _exit(1); } } while (0)
enum { P = 4096, RW = PROT_READ | PROT_WRITE };
typedef volatile unsigned char *view;

int main(void) {
    int fd = memfd_create("alias", MFD_ALLOW_SEALING);
    CHECK(fd >= 0 && ftruncate(fd, 2*P) == 0);
    CHECK(pwrite(fd, "A", 1, 0) == 1 && pwrite(fd, "B", 1, P) == 1);
    view tail = mmap(NULL, P, PROT_READ, MAP_SHARED, fd, P);
    CHECK(tail != MAP_FAILED && tail[0] == 'B');
    // The only shared view is read-only but can still become writable.
    CHECK(fcntl(fd, F_ADD_SEALS, F_SEAL_WRITE) == -1 && errno == EBUSY);
    CHECK(fcntl(fd, F_GET_SEALS) == 0);
    view both = mmap(NULL, 2*P, RW, MAP_SHARED, fd, 0);
    CHECK(both != MAP_FAILED && both[0] == 'A' && both[P] == 'B');
    both[P] = 'C';
    CHECK(tail[0] == 'C');
    CHECK(mprotect((void *)tail, P, RW) == 0);
    tail[0] = 'D';
    CHECK(both[P] == 'D' && both[0] == 'A');
    char byte;
    CHECK(pread(fd, &byte, 1, P) == 1 && byte == 'D');
    CHECK(pwrite(fd, "E", 1, P) == 1 && tail[0] == 'E' && both[P] == 'E');
    view copy = mmap(NULL, P, RW, MAP_PRIVATE, fd, P);
    CHECK(copy != MAP_FAILED && copy[0] == 'E');
    copy[0] = 'X'; // Dirty before further file changes: no clean-private assumption.
    CHECK(tail[0] == 'E' && both[P] == 'E');
    view anon = mmap(NULL, P, RW, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    CHECK(anon != MAP_FAILED && !anon[0] && !anon[P-1]);
    anon[0] = 'F';
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        CHECK(anon[0] == 'F' && copy[0] == 'X' && tail[0] == 'E');
        copy[0] = 'Y';
        tail[0] = 'G';
        CHECK(both[P] == 'G' && munmap((void *)tail, P) == 0);
        both[P] = 'H';
        anon[P-1] = both[P];
        CHECK(munmap((void *)anon, P) == 0 && munmap((void *)both, 2*P) == 0);
        _exit(0);
    }
    int status;
    CHECK(waitpid(pid, &status, 0) == pid && status == 0);
    CHECK(anon[0] == 'F' && anon[P-1] == 'H' && copy[0] == 'X');
    CHECK(tail[0] == 'H' && both[P] == 'H' && both[0] == 'A');
    CHECK(munmap((void *)both, 2*P) == 0);
    tail[0] = 'I';
    CHECK(pread(fd, &byte, 1, P) == 1 && byte == 'I');
    CHECK(fcntl(fd, F_ADD_SEALS, F_SEAL_WRITE) == -1 && errno == EBUSY);
    view fixed = mmap((void *)tail, P, RW, MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(fixed == tail && !fixed[0]);
    fixed[0] = 'J';
    CHECK(fcntl(fd, F_ADD_SEALS, F_SEAL_WRITE) == 0);
    CHECK(pread(fd, &byte, 1, P) == 1 && byte == 'I' && copy[0] == 'X');
    CHECK(munmap((void *)fixed, P) == 0 && munmap((void *)copy, P) == 0);
    CHECK(close(fd) == 0);
    // Force virtual address reuse, without assuming a physical allocation order.
    for (int i = 0; i < 16; ++i) {
        CHECK(munmap((void *)anon, P) == 0);
        view fresh = mmap((void *)anon, P, RW, MAP_FIXED | MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        CHECK(fresh == anon);
        for (int j = 0; j < P; ++j) {
            CHECK(!fresh[j]);
            fresh[j] = i + 1;
        }
        anon = fresh;
    }
    CHECK(munmap((void *)anon, P) == 0);
    printf("alias %c\n", byte);
    return 0;
}
'''


class SharedAlias(unittest.TestCase):
    def reference(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        binary = self.cwd / 'sharedalias'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), timeout=30, check=True)
        native = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'alias I\n'), native.stderr)
        return binary, native.stdout

    def test_native(self):
        self.reference()

    def test_guest(self):
        binary, native = self.reference()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/sharedalias', binary, '--', '/sharedalias'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
