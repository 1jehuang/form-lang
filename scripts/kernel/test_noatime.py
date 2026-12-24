"""O_NOATIME owner opens and repinned guard regressions."""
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
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERROR(x, e) CHECK((x) == -1 && errno == (e))
static long acquire(int api, const char *name, unsigned flags) {
    unsigned long h[] = {flags, 0, 0};
    if (!api) return syscall(2, name, flags, 0);
    if (api == 1) return syscall(257, AT_FDCWD, name, flags, 0);
    return syscall(437, AT_FDCWD, name, h, sizeof h);
}
int main(void) {
    CHECK(!mkdir("owned", 0700));
    int fd = open("owned/item", O_CREAT|O_EXCL|O_WRONLY, 0600);
    CHECK(fd >= 0 && write(fd, "x", 1) == 1 && !close(fd));
    const struct timespec times[] = {{123456789, 0}, {123456790, 0}};
    CHECK(!utimensat(AT_FDCWD, "owned/item", times, 0));
    for (int api = 0; api < 3; ++api) {
        fd = acquire(api, "owned/item", O_NOATIME);
        char c;
        struct stat st;
        CHECK(fd >= 0 && read(fd, &c, 1) == 1 && c == 'x');
        CHECK(!fstat(fd, &st) && st.st_atim.tv_sec == times[0].tv_sec);
        CHECK((fcntl(fd, F_GETFL) & ~0x8000) == O_NOATIME && !close(fd));
        fd = acquire(api, "owned", 0xf0800);
        CHECK(fd >= 0 && (fcntl(fd, F_GETFL) & ~(0x8000|O_NOFOLLOW)) == 0x50800);
        char buf[512];
        CHECK(fcntl(fd, F_GETFD) == FD_CLOEXEC && syscall(217, fd, buf, sizeof buf) > 0);
        CHECK(!close(fd));
        ERROR(acquire(api, "owned/item", O_DIRECTORY|O_NOATIME), ENOTDIR);
        long path = acquire(api, "owned", O_PATH|O_DIRECTORY|O_NOATIME);
        if (api == 2) CHECK(path == -1 && errno == EINVAL);
        else CHECK(path >= 0 && fcntl(path, F_GETFL) == (O_PATH|O_DIRECTORY) && !close(path));
    }
    puts("noatime ok");
    return 0;
}
'''
class NoAtime(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(output, b'noatime ok\n')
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
        source = self.cwd / 'Open.form'
        plan = self.cwd / 'OpenFlow.form'
        code, flow = source.read_text(), plan.read_text()
        command = (FORM, '--proof-frame', source.name, frame)
        self.run_tool(*command)
        good = frame.read_bytes()
        self.assertTrue(good)
        old = '0xffa0603c'
        for new in ('0xffa4603c', '0xffa0203c'):
            with self.subTest(mask=new):
                profile.write_bytes(original)
                self.assertEqual(code.count('bits = flags & ' + old), 1)
                self.assertEqual(flow.count(old), 1)
                source.write_text(code.replace('bits = flags & ' + old, 'bits = flags & ' + new))
                plan.write_text(flow.replace(old, new))
                stale = self.run_tool(*command, check=False)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module Open [0-9a-f]{64}$',
                                         b'module Open ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                failure = self.run_tool(*command, check=False)
                self.assertEqual(failure.returncode, 1)
                self.assertEqual(failure.stderr, b'declaration NoAtimeChecked failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
