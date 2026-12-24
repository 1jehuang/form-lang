"""Shared status Linux comparison and paired repinned guard regressions."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)
#define ERROR(e, code) CHECK((e) == -1 && errno == (code))
int main(void) {
    // Explicit x86-64 kernel O_LARGEFILE (glibc's macro is zero).
    const int base = O_RDWR | O_NOFOLLOW | O_SYNC | 0x8000;
    int fd = open("flags", base|O_CLOEXEC|O_CREAT|O_EXCL|O_NOATIME, 0600);
    CHECK(fd >= 0 && fcntl(fd, F_GETFL) == (base|O_NOATIME));
    int copy = dup(fd);
    CHECK(copy >= 0 && !fcntl(copy, F_GETFD) && fcntl(fd, F_GETFD) == FD_CLOEXEC);
    CHECK(!fcntl(copy, F_SETFL, fcntl(fd, F_GETFL)));
    CHECK(fcntl(fd, F_GETFL) == (base|O_NOATIME));
    CHECK(write(fd, "a", 1) == 1 && lseek(copy, 0, SEEK_SET) == 0);
    CHECK(!fcntl(copy, F_SETFL, O_WRONLY|O_APPEND|O_NONBLOCK));
    CHECK(fcntl(fd, F_GETFL) == (base|O_APPEND|O_NONBLOCK));
    CHECK(write(fd, "b", 1) == 1 && lseek(fd, 0, SEEK_SET) == 0);
    CHECK(!fcntl(fd, F_SETFL, O_NOATIME));
    CHECK(fcntl(copy, F_GETFL) == (base|O_NOATIME));
    char buf[2];
    CHECK(read(copy, buf, 2) == 2 && buf[0] == 'a' && buf[1] == 'b');
    CHECK(!close(copy) && !close(fd));
    CHECK(!mkdir("dir", 0700));
    int dir = open("dir", O_DIRECTORY|O_NOFOLLOW|O_NOATIME|0x8000);
    CHECK(dir >= 0 && fcntl(dir, F_GETFL) == (O_DIRECTORY|O_NOFOLLOW|O_NOATIME|0x8000));
    CHECK(!fcntl(dir, F_SETFL, 0) && fcntl(dir, F_GETFL) == (O_DIRECTORY|O_NOFOLLOW|0x8000));
    CHECK(!close(dir));
    int path = open("flags", O_PATH|O_NOFOLLOW|O_NOATIME);
    CHECK(path >= 0 && fcntl(path, F_GETFL) == (O_PATH|O_NOFOLLOW));
    ERROR(fcntl(path, F_SETFL, O_NOATIME), EBADF);
    CHECK(!close(path));
    puts("flag control ok");
    return 0;
}
'''


class FlagControl(unittest.TestCase):
    probe = PROBE
    expected = b'flag control ok\n'
    mutations = (
        ('fdInstall_scan', 'SlotFlow', 'FlagInstallChecked', '0x579c03', '0x539c03'),
        ('fdInstall_scan', 'SlotFlow', 'FlagInstallChecked', '0x579c03', '0x559c03'),
        ('fdControl', 'FdFlow', 'FlagControlChecked', '0xffa863fc', '0xffac63fc'),
        ('fdControl', 'FdFlow', 'FlagControlChecked', '0xffa863fc', '0xffa823fc'),
        ('fdControl', 'FdFlow', 'FlagControlChecked', '0xfffbf3ff', '0xfffff3ff'),
        ('fdControl', 'FdFlow', 'FlagControlChecked', '0x40c00', '0xc00'),
    )

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 180
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=self.probe.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(output, self.expected)
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                p = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                  '--elf', '/probe', binary, '--', '/probe', check=False)
                self.assertEqual((p.returncode, p.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output +
                                  b'\nForm Kernel: exit 0x0 \n'), p.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Fd.form'
        code = source.read_bytes()

        def check():
            return self.run_tool(FORM, '--proof-frame', 'Fd.form', frame, check=False)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, module, law, old, new in self.mutations:
            before, after = old, new
            plan = self.cwd / (module + '.form')
            flow = plan.read_text()
            self.assertEqual(flow.count(old), 1)
            self.assertEqual(code.count(before.encode()), 1)
            source.write_bytes(code.replace(before.encode(), after.encode()))
            for paired in (False, True):
                with self.subTest(segment=segment, paired=paired):
                    plan.write_text(flow.replace(old, new) if paired else flow)
                    failed = law if paired else 'ArchFlow_' + segment
                    profile.write_bytes(original)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Fd [0-9a-f]{64}$',
                                             b'module Fd ' + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {failed} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            plan.write_text(flow)


if __name__ == '__main__':
    unittest.main()
