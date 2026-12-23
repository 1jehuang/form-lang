"""File watch descriptor ABI comparisons with coordinated proof mutations."""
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
#include <poll.h>
#include <stdio.h>
#include <sys/inotify.h>
#include <sys/stat.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int observed(int fd, int wd, unsigned mask) {
    struct pollfd p = {fd, POLLIN, 0};
    struct inotify_event e;
    if (poll(&p, 1, 0) != 1 || p.revents != POLLIN) return 0;
    if (read(fd, &e, sizeof e) != sizeof e) return 0;
    return e.wd == wd && e.mask == mask && !e.cookie && !e.len && !poll(&p, 1, 0);
}
int main(void) {
    int f = open("watched", O_CREAT | O_RDWR | O_EXCL, 0600);
    CHECK(f >= 0);
    int original = inotify_init1(IN_NONBLOCK);
    CHECK(original >= 0);
    int wd = inotify_add_watch(original, "watched", IN_ACCESS | IN_MODIFY | IN_ATTRIB);
    CHECK(wd >= 0);
    int fd = dup(original);
    CHECK(fd >= 0 && !close(original));
    CHECK(lseek(fd, 123, SEEK_SET) == 0);
    char b = 0;
    CHECK(pread(fd, &b, 1, 0) == -1 && errno == ESPIPE);
    CHECK(!read(f, &b, 1) && !write(f, &b, 0));
    CHECK(ftruncate(f, -1) == -1 && errno == EINVAL);
    struct pollfd p = {fd, POLLIN, 0};
    CHECK(!poll(&p, 1, 0));
    CHECK(write(f, "x", 1) == 1 && observed(fd, wd, IN_MODIFY));
    CHECK(pread(f, &b, 1, 0) == 1 && b == 'x' && observed(fd, wd, IN_ACCESS));
    CHECK(!fchmod(f, 0640) && observed(fd, wd, IN_ATTRIB));
    CHECK(!ftruncate(f, 3) && observed(fd, wd, IN_MODIFY));
    CHECK(!truncate("watched", 2) && observed(fd, wd, IN_MODIFY));
    int other = open("watched", O_WRONLY | O_TRUNC);
    CHECK(other >= 0 && observed(fd, wd, IN_MODIFY));
    CHECK(!close(other) && !close(fd) && !close(f));
    CHECK(!unlink("watched"));
    puts("watchfile");
    return 0;
}
'''

class WatchFile(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'watchfile'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'watchfile\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/watchfile', binary, '--', '/watchfile'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_dispatch(self):
        cases = (
            ('Fd', 'Slot', 'fdDrop', 'HandleCloseChecked',
             '15 goto queueClose', '16 goto queueClose', '0xf) (mqClose', '0x10) (mqClose'),
            ('Fd', 'FileIO', 'fdTransfer', 'HandleTransferChecked',
             '15 goto invalid', '16 goto invalid', '0xf) (ret (wrap (lit 0x0)', '0x10) (ret (wrap (lit 0x0)'),
            ('Fd', 'FileIO', 'fdTransfer_start', 'HandleTransferChecked',
             '14 goto notifyIO', '16 goto notifyIO', '0xe) (route watch)', '0x10) (route watch)'),
            ('Fd', 'FileIO', 'fdTransfer_source', 'FileNoticeChecked',
             'watchEvent node 1', 'watchEvent node 2', 'notify node (lit 0x1)', 'notify node (lit 0x2)'),
            ('Fd', 'FileIO', 'fdTransfer_validate', 'FileNoticeChecked',
             'call kCopy data buf count\ncall watchEvent node 2',
             'call watchEvent node 2\ncall kCopy data buf count',
             'copy (plus base off) buf count (fun (ignored : V) =>\n    notify node (lit 0x2) (fun (sent : V) =>',
             'notify node (lit 0x2) (fun (sent : V) =>\n    copy (plus base off) buf count (fun (ignored : V) =>'),
            ('Poll', 'Poll', 'fdReady', 'HandleReadinessChecked',
             '14 goto notifyReady', '16 goto notifyReady', '0xe) (watch desc', '0x10) (watch desc'),
            ('Poll', 'Poll', 'fdReady', 'HandleReadinessChecked',
             '15 goto queueReady', '16 goto queueReady', '0xf) (queue desc', '0x10) (queue desc'),
        )
        check_dispatch(self, HERE, FORM, cases)


if __name__ == '__main__':
    unittest.main()
