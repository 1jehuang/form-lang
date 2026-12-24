"""Check partial-page shrink and seals on duplicated descriptors."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from mutation_plan import check_dispatch

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(expr) do { if (!(expr)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(expr, code) CHECK((expr) == -1 && errno == (code))
#define CREATE(name, flags) syscall(SYS_memfd_create, name, flags)
#define ADD(fd, bits) fcntl(fd, F_ADD_SEALS, bits)
#define GET(fd) fcntl(fd, F_GET_SEALS)
int main(void) {
    int fd = CREATE("tail", MFD_ALLOW_SEALING);
    CHECK(fd >= 0);
    int alias = dup(fd);
    CHECK(alias >= 0 && pwrite(fd, "xyz", 3, 4093) == 3);
    CHECK(!ftruncate(alias, 4094));
    char *page = mmap(NULL, 4096, PROT_READ, MAP_SHARED, fd, 0);
    CHECK(page != MAP_FAILED && page[4093] == 'x' && !page[4094] && !page[4095]);
    CHECK(!munmap(page, 4096));
    int seals = F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE;
    CHECK(!ADD(alias, seals) && GET(fd) == seals);
    FAIL(ftruncate(fd, 4093), EPERM);
    FAIL(ftruncate(alias, 4095), EPERM);
    CHECK(!ftruncate(fd, 4094));
    CHECK(lseek(fd, 4093, SEEK_SET) == 4093);
    FAIL(write(alias, "a", 1), EPERM);
    FAIL(pwrite(fd, "b", 1, 4093), EPERM);
    char c;
    CHECK(read(fd, &c, 1) == 1 && c == 'x' && read(alias, &c, 1) == 0);
    puts("sealed");
    return 0;
}
'''


class SealControl(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def reference(self):
        binary = self.cwd / 'sealcontrol'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), timeout=30, check=True)
        native = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'sealed\n'), native.stderr)
        return binary, native.stdout

    def test_native(self):
        self.reference()

    def test_guest(self):
        binary, native = self.reference()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/sealcontrol', binary, '--', '/sealcontrol'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_mutations(self):
        cases = (
            ('Fd', 'FileIO', 'fdTransfer_output', 'FdWriteDenied',
             'err = call memWrite node', 'err = call memWrite desc',
             'memWrite node (fun', 'memWrite desc (fun'),
            ('Fd', 'Slot', 'fdResize', 'FdResizeDenied',
             'err = call memResize node size', 'err = call memResize node cap',
             'memResize node size (fun', 'memResize node cap (fun'),
        )
        check_dispatch(self, HERE, FORM, cases)


if __name__ == '__main__':
    unittest.main()
