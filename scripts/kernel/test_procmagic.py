"""Procfs statfs selection, native path comparison and repinned proof checks."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <sys/vfs.h>
#include <sys/syscall.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
_Static_assert(sizeof(struct statfs) == 120, "x86-64 Linux ABI");
static int verify(const struct statfs *s, int proc, int guest) {
    if (proc) {
        CHECK(s->f_type == 0x9fa0 && s->f_bsize == 4096 && s->f_frsize == 4096);
        CHECK(s->f_namelen == 255 && !s->f_blocks && !s->f_bfree && !s->f_bavail);
        CHECK(!s->f_files && !s->f_ffree);
    }
    if (guest) {
        CHECK(s->f_bsize == 4096 && s->f_frsize == 4096 && s->f_namelen == 255);
        CHECK(s->f_fsid.__val[0] == (proc ? 2 : 1) && !s->f_fsid.__val[1]);
        CHECK(s->f_flags == (proc ? 1071 : 1056));
        for (int i = 0; i < 4; ++i) CHECK(!s->f_spare[i]);
        if (!proc) {
            CHECK(s->f_type == 0x01021994 && s->f_blocks > 0);
            CHECK(s->f_bfree == s->f_bavail && s->f_bfree <= s->f_blocks);
            CHECK(s->f_files == 65536 && s->f_ffree <= s->f_files);
        }
    }
    return 0;
}
int main(int argc, char **argv) {
    int guest = argc == 2 && !strcmp(argv[1], "guest");
    const char *paths[] = {"/", "/proc", "/proc/self/status"};
    struct statfs byname, byfd;
    for (int i = 0; i < 3; ++i) {
        memset(&byname, 0xa5, sizeof byname);
        CHECK(!statfs(paths[i], &byname));
        CHECK(!verify(&byname, i != 0, guest));
        CHECK(syscall(SYS_statfs, paths[i], 1UL) == -1 && errno == EFAULT);
        for (int j = 0; j < 2; ++j) {
            int fd = open(paths[i], j ? O_PATH : O_RDONLY);
            CHECK(fd >= 0);
            memset(&byfd, 0xa5, sizeof byfd);
            CHECK(!fstatfs(fd, &byfd));
            CHECK(!verify(&byfd, i != 0, guest));
            CHECK(byfd.f_type == byname.f_type && byfd.f_flags == byname.f_flags);
            CHECK(!memcmp(&byfd.f_fsid, &byname.f_fsid, sizeof byfd.f_fsid));
            CHECK(syscall(SYS_fstatfs, fd, 1UL) == -1 && errno == EFAULT);
            CHECK(!close(fd));
        }
    }
    CHECK(syscall(SYS_fstatfs, -1, 1UL) == -1 && errno == EBADF);
    CHECK(syscall(SYS_statfs, "/proc/no-such-procmagic", 1UL) == -1 && errno == ENOENT);
    puts("procmagic ok");
    return 0;
}
'''


class ProcMagic(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def probe(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'procmagic ok\n')
        return binary, native

    def test_native(self):
        self.probe()

    def test_guest(self):
        binary, native = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe', 'guest'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def _change(self, text, old, new, count=1):
        # A shared assignment can appear in several arms of the expanded
        # flow. Require its exact multiplicity, including the writable arm.
        self.assertEqual(text.count(old), count, old)
        return text.replace(old, new)

    def test_repinned(self):
        for module, cases in self.mutations():
            baseline = self._valid_frame(module)
            profile = self.cwd / 'Architecture.form'
            source = self.cwd / (module + '.form')
            plans = self.cwd / (module + 'Flow.form')
            originals = {path: path.read_bytes() for path in (profile, source, plans)}
            for old, new, pair, *copies in cases:
                with self.subTest(change=new, pair=pair):
                    try:
                        code = self._change(source.read_text(), old, new, *copies)
                        source.write_text(code)
                        if pair:
                            flow = plans.read_text()
                            for edit in pair if isinstance(pair, list) else [pair]:
                                flow = self._change(flow, *edit)
                            plans.write_text(flow)
                            failed = 'StorageMountChecked'
                        else:
                            failed = 'ArchFlow_' + ('storageCall' if module == 'Storage' else 'storageStats')
                        self._assert_repinned_rejected(baseline, failed.encode())
                    finally:
                        for path, data in originals.items():
                            path.write_bytes(data)

    @staticmethod
    def mutations():
        yield 'Storage', [
            ('storageStats node buf ns', 'storageStats ns buf ns', None),
            ('node = load64 desc\nerr = 38', 'node = load64 desc 8\nerr = 38', None),
        ]
        yield 'StorageStats', [
            ('value == 1 goto procfs', 'value == 0 goto procfs', None),
            ('userOk buf 120 1', 'userOk buf 120 0',
             ('permit buf length (lit 0x1)', 'permit buf length (lit 0x0)')),
            ('value == 0 goto fail', 'value == 1 goto fail',
             ('eq ok z', 'eq ok (lit 0x1)')),
            ('kZero buf 120', 'kZero buf 112',
             ('clear buf length', 'clear buf (lit 0x70)')),
            ('mntProc node', 'mntProc ns', ('isProc node', 'isProc state')),
            ('value == 1 goto procfs', 'value == 0 goto procfs',
             ('eq mount (lit 0x1)', 'eq mount z')),
            ('0x9fa0', '0x9fa1', ('0x9fa0', '0x9fa1')),
            ('device = 2', 'device = 1', ('finish (lit 0x2)', 'finish (lit 0x1)')),
            ('flags = 1071\nstore64 buf 0x9fa0', 'flags = 1070\nstore64 buf 0x9fa0',
             ('(lit 0x2) (lit 0x42f)', '(lit 0x2) (lit 0x42e)')),
            ('flags = 1056', 'flags = 1071', ('(lit 0x420)', '(lit 0x42f)', 2)),
        ]


if __name__ == '__main__':
    unittest.main()
