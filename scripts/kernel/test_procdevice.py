"""Compare stat and statx across the root and proc mount boundary."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'

PROBE = r'''
#define _GNU_SOURCE
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/sysmacros.h>
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ORD 0x1000u
#define UNIQUE 0x4000u
#define ROOT_BIT 0x2000ULL
static unsigned long long ids[2][2];
static dev_t devices[2];
static int query(const char *path, int proc, int root, int guest) {
    struct stat st, opened;
    CHECK(!stat(path, &st));
    if (root) devices[proc] = st.st_dev;
    CHECK(devices[proc] == st.st_dev);
    if (guest) CHECK(st.st_dev == makedev(0, proc + 1));
    int fd = open(path, O_PATH);
    CHECK(fd >= 0 && !fstat(fd, &opened));
    CHECK(opened.st_dev == st.st_dev && opened.st_ino == st.st_ino);
    unsigned masks[] = {0, ORD, UNIQUE, ORD | UNIQUE};
    for (int byfd = 0; byfd < 2; byfd++) {
        for (unsigned i = 0; i < sizeof masks / sizeof *masks; i++) {
            struct statx sx;
            unsigned unique = !!(masks[i] & UNIQUE);
            CHECK(!syscall(SYS_statx, byfd ? fd : AT_FDCWD, byfd ? "" : path,
                           byfd ? AT_EMPTY_PATH : 0, masks[i], &sx));
            CHECK((sx.stx_mask & (ORD | UNIQUE)) == (unique ? UNIQUE : ORD));
            CHECK(makedev(sx.stx_dev_major, sx.stx_dev_minor) == st.st_dev);
            CHECK(sx.stx_attributes_mask & ROOT_BIT);
            CHECK(!!(sx.stx_attributes & ROOT_BIT) == root);
            if (!ids[proc][unique]) ids[proc][unique] = sx.stx_mnt_id;
            CHECK(sx.stx_mnt_id && sx.stx_mnt_id == ids[proc][unique]);
            if (guest) CHECK(sx.stx_mnt_id == (unique ? 0x80000001ULL : 1) + proc);
        }
    }
    CHECK(!close(fd));
    return 0;
}
int main(int argc, char **argv) {
    int guest = argc > 1;
    CHECK(!query("/", 0, 1, guest));
    CHECK(!query("/proc", 1, 1, guest));
    CHECK(!query("/proc/self/status", 1, 0, guest));
    CHECK(!query("/proc/sys/kernel", 1, 0, guest));
    CHECK(!query("/proc/meminfo", 1, 0, guest));
    CHECK(!query("/proc/..", 0, 1, guest));
    if (guest) {
        CHECK(!query(argv[0], 0, 0, guest));
        // A synthetic nofollow link has no backing node in Form.
        struct statx sx;
        CHECK(!syscall(SYS_statx, AT_FDCWD, "/proc/self/exe", AT_SYMLINK_NOFOLLOW, ORD, &sx));
        CHECK(sx.stx_dev_minor == 1 && sx.stx_mnt_id == 1);
        CHECK(!(sx.stx_attributes & ROOT_BIT));
    }
    CHECK(devices[0] != devices[1]);
    CHECK(ids[0][0] != ids[1][0] && ids[0][1] != ids[1][1]);
    puts("proc device ok");
    return 0;
}
'''


class ProcDevice(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'procdevice'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, timeout=45)
        native = subprocess.check_output([binary], timeout=45)
        self.assertEqual(native, b'proc device ok\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/procdevice', binary, '--', '/procdevice', 'guest'],
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
