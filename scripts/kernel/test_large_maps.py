"""Sparse Firefox-sized reservations and the guest's inclusive 16 GiB PROT_NONE cap."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
OK = b'large maps ok\n'
PROBE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)

int main(int argc, char **argv) {
    const size_t page = 4096, cap = 0x80000000UL;
    const size_t reserve = 0x400000000UL;
    const size_t spans[] = {0x7fc00000UL, cap, cap + page, reserve};
    const int flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE;
    const int exact = flags | MAP_FIXED_NOREPLACE;
    const int rw = PROT_READ | PROT_WRITE;
    CHECK(argc == 1 || (argc == 2 && !strcmp(argv[1], "guest")));
    for (size_t i = 0; i < sizeof spans / sizeof spans[0]; ++i) {
        size_t n = spans[i];
        unsigned char *base = mmap(NULL, n, PROT_NONE, flags, -1, 0);
        CHECK(base != MAP_FAILED);
        unsigned char *last = base + (n - page);
        errno = 0;
        CHECK(mmap(last, page, rw, exact, -1, 0) == MAP_FAILED && errno == EEXIST);
        CHECK(mprotect(base, page, rw) == 0);
        CHECK(mprotect(last, page, rw) == 0);
        volatile unsigned char *p = base;
        p[0] = 0x35;
        p[n - 1] = 0xa7;
        if (argc == 2) {
            /* Policy checks, not assertions about the Linux host. Large shared
               and fd-backed maps must not use the private anonymous allowance. */
            const size_t over = cap / 2 + page;
            int fd = open("/dev/zero", O_RDONLY);
            CHECK(fd >= 0);
            errno = 0;
            CHECK(mmap(NULL, over, PROT_NONE, MAP_PRIVATE, fd, 0) == MAP_FAILED
                  && errno == ENOMEM);
            CHECK(close(fd) == 0);
            errno = 0;
            CHECK(mmap(NULL, over, PROT_NONE, MAP_SHARED | MAP_ANONYMOUS, -1, 0)
                  == MAP_FAILED && errno == ENOMEM);
            errno = 0;
            CHECK(mmap(NULL, reserve + 1, PROT_NONE, flags, -1, 0) == MAP_FAILED
                  && errno == ENOMEM);
            errno = 0;
            CHECK(munmap(base, reserve + page) == -1 && errno == ENOMEM);
            for (int prot = 1; prot <= 7; ++prot) {
                errno = 0;
                CHECK(mmap(NULL, cap + 1, prot, flags, -1, 0) == MAP_FAILED
                      && errno == ENOMEM);
            }
            if (n > cap) {
                errno = 0;
                CHECK(mprotect(base, cap + 1, PROT_NONE) == -1 && errno == ENOMEM);
                errno = 0;
                CHECK(madvise(base, cap + 1, MADV_NORMAL) == -1 && errno == ENOMEM);
            }
        }
        errno = 0;
        CHECK(mmap(base, n, PROT_NONE, exact, -1, 0) == MAP_FAILED && errno == EEXIST);
        CHECK(p[0] == 0x35 && p[n - 1] == 0xa7);
        CHECK(munmap(base, n) == 0);
        CHECK(mmap(base, n, PROT_NONE, exact, -1, 0) == base);
        CHECK(mprotect(base, page, rw) == 0);
        CHECK(mprotect(last, page, rw) == 0);
        for (size_t j = 0; j < page; ++j)
            CHECK(p[j] == 0 && p[n - page + j] == 0);
        CHECK(munmap(base, n) == 0);
    }
    void *readable = mmap(NULL, cap, PROT_READ, flags, -1, 0);
    CHECK(readable != MAP_FAILED && munmap(readable, cap) == 0);
    if (argc == 2) puts("guest cap ok");
    puts("large maps ok");
    return 0;
}
"""


class LargeMaps(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'large_maps'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def test_native(self):
        result = subprocess.run([self.probe()], capture_output=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, OK, b''))

    def test_guest(self):
        binary = self.probe()
        expected = (b'Form Kernel: x86_64\nguest cap ok\n' + OK +
                    b'\nForm Kernel: exit 0x0 \n')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/large_maps', binary, '--', '/large_maps', 'guest'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=180)
                self.assertEqual((result.returncode, result.stdout), (0, expected), result.stderr)


if __name__ == '__main__':
    unittest.main()
