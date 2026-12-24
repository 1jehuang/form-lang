"""Regular proc dispatch, native path comparison and repinned proof checks."""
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
#include <sys/stat.h>
#include <sys/syscall.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(void) {
    const char *path = "/proc/self/status";
    char buf[8];
    CHECK(open(path, O_DIRECTORY) == -1 && errno == ENOTDIR);
    int fd = open(path, O_PATH | O_WRONLY | O_TRUNC | O_CLOEXEC);
    CHECK(fd >= 0 && fcntl(fd, F_GETFL) == O_PATH);
    CHECK(read(fd, buf, 1) == -1 && errno == EBADF);
    CHECK(!close(fd));
    fd = open(path, O_RDONLY | O_CLOEXEC);
    CHECK(fd >= 0 && fcntl(fd, F_GETFD) == FD_CLOEXEC);
    CHECK(read(fd, buf, 5) == 5 && !memcmp(buf, "Name:", 5));
    CHECK(!close(fd));
    fd = open("/proc/sys/kernel/ostype", O_RDONLY);
    CHECK(fd >= 0 && read(fd, buf, 5) == 5 && !memcmp(buf, "Linux", 5));
    CHECK(!close(fd));
    puts("proc ok");
    return 0;
}
'''


class Open(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def probe(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'proc ok\n')
        return binary, native

    def test_native(self):
        self.probe()

    def test_guest(self):
        binary, native = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for file in HERE.glob('*.form'):
            shutil.copyfile(file, self.cwd / file.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        source, plans = self.cwd / 'Open.form', self.cwd / 'OpenFlow.form'
        code, flow = source.read_text(), plans.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Open.form', frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        # Change executable and plan together, keeping the independent laws.
        for failed, old, new, pair in [
            ('ProcOpenRouteChecked', 'procTagLive node', 'procTagLive flags',
             ('tagOf node', 'tagOf flags')),
            ('ProcOpenRouteChecked', 'bits != 0 goto procRead', 'bits != 1 goto procRead',
             ('eq tag z', 'eq tag (lit 0x1)')),
            ('ProcOpenRouteChecked', 'procFile num node flags bits', 'procFile num node kind bits',
             ('snapshot num node flags tag', 'snapshot num node kind tag')),
            ('ArchFlow_fdOpen_regular', 'procTagLive node', 'procTagLive kind', None),
        ]:
            with self.subTest(change=new):
                self.assertEqual(code.count(old), 1, old)
                source.write_text(code.replace(old, new))
                if pair:
                    self.assertEqual(flow.count(pair[0]), 1)
                plans.write_text(flow.replace(*pair) if pair else flow)
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module Open [0-9a-f]{64}$',
                                         b'module Open ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {failed} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
