"""Character device dispatch and path-only descriptors."""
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
#include <sys/ioctl.h>
int main(void) {
    const char *name = "/dev/ptmx";
    unsigned n;
    ERROR(open(name, O_CREAT|O_EXCL|O_RDWR, 0600), EEXIST);
    ERROR(open(name, O_DIRECTORY), ENOTDIR);
    int path = open(name, O_PATH|O_RDWR|O_TRUNC|O_CLOEXEC);
    CHECK(path >= 0 && fcntl(path, F_GETFL) == O_PATH);
    ERROR(ioctl(path, TIOCGPTN, &n), EBADF);
    CHECK(!close(path));
    int master = open(name, O_RDWR|O_NOCTTY|O_CLOEXEC);
    CHECK(master >= 0 && fcntl(master, F_GETFD) == FD_CLOEXEC);
    CHECK(!ioctl(master, TIOCGPTN, &n) && !close(master));
    puts("ttyroute ok");
    return 0;
}
'''
class TtyRoute(unittest.TestCase):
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
        self.assertEqual(output, b'ttyroute ok\n')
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
        cases = [
            ('if bits == 0x2000 goto terminal', 'if bits == 0x6000 goto terminal',
             '(lit 0x2000) (terminal', '(lit 0x6000) (terminal'),
            ('ptyOpen num node flags', 'ptyOpen num node kind',
             'terminal num node flags', 'terminal num node kind'),
            ('if kind != 0 goto install', 'if kind != 1 goto install',
             'eq kind z', 'eq kind (lit 0x1)'),
            ('if bits == 0xc0 goto exists', 'if bits == 0x40 goto exists',
             '(lit 0xc0) (ret (wrap z (lit 0x11)))', '(lit 0x40) (ret (wrap z (lit 0x11)))'),
        ]
        root = 'Open'
        law = 'TerminalRouteChecked'
        plan = self.cwd / 'OpenFlow.form'
        source = self.cwd / (root + '.form')
        code = source.read_text()
        command = (FORM, '--proof-frame', source.name, frame)
        self.run_tool(*command)
        good = frame.read_bytes()
        self.assertTrue(good)
        for old, new, before, after in cases:
            with self.subTest(mutation=new):
                flow = plan.read_text()
                self.assertEqual(code.count(old), 1)
                self.assertEqual(flow.count(before), 1)
                try:
                    source.write_text(code.replace(old, new))
                    plan.write_text(flow.replace(before, after, 1))
                    stale = self.run_tool(*command, check=False)
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    key = b'module ' + root.encode() + b' '
                    updated, count = re.subn(rb'(?m)^' + key + rb'[0-9a-f]{64}$', key + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    failure = self.run_tool(*command, check=False)
                    self.assertEqual(failure.returncode, 1)
                    self.assertEqual(failure.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
                finally:
                    source.write_text(code)
                    plan.write_text(flow)
                    profile.write_bytes(original)


if __name__ == '__main__':
    unittest.main()
