"""Linux x86-64 named pipe open routing and truncate behavior."""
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
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
int main(void) {
    const char *p = "fifo";
    CHECK(!syscall(SYS_mknod, p, S_IFIFO | 0600, 0));
    CHECK(!symlink(p, "link"));
    ERR(open("link", O_WRONLY | O_NONBLOCK | O_NOFOLLOW), ELOOP);
    CHECK(!unlink("link"));
    int h = open(p, O_PATH | O_WRONLY | O_TRUNC);
    CHECK(h >= 0);
    ERR(open(p, O_DIRECTORY | O_NONBLOCK), ENOTDIR);
    ERR(open(p, O_PATH | O_DIRECTORY), ENOTDIR);
    ERR(open(p, O_CREAT | O_EXCL | O_WRONLY | O_NONBLOCK, 0600), EEXIST);
    /* An O_PATH handle is not a reader. */
    ERR(open(p, O_WRONLY | O_NONBLOCK), ENXIO);
    CHECK(!close(h));
    int r = open(p, O_RDONLY | O_NONBLOCK);
    CHECK(r >= 0);
    int w = open(p, O_WRONLY | O_NONBLOCK);
    CHECK(w >= 0 && write(w, "x", 1) == 1);
    int t = open(p, O_WRONLY | O_NONBLOCK | O_TRUNC);
    CHECK(t >= 0);
    ERR(syscall(SYS_truncate, p, 0), EINVAL);
    char c;
    CHECK(read(r, &c, 1) == 1 && c == 'x');
    CHECK(!close(t) && !close(w) && !close(r));
    ERR(open(p, O_WRONLY | O_NONBLOCK), ENXIO);
    CHECK(!unlink(p));
    puts("fifoopen ok");
    return 0;
}
'''


class FifoOpen(unittest.TestCase):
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
        self.assertEqual(output, b'fifoopen ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                p = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                  '--elf', '/probe', binary, '--', '/probe', 'strict', check=False)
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
        flow = self.cwd / 'OpenFlow.form'
        plan = flow.read_text()
        code = source.read_text()
        command = (FORM, '--proof-frame', source.name, frame)
        self.run_tool(*command)
        good = frame.read_bytes()
        self.assertTrue(good)
        self.run_tool(FORM, '--check', 'FifoOpenLaw.form')
        cases = [
            ('if bits == 0x1000 goto namedPipe', 'if bits == 0x6000 goto namedPipe',
             '0x1000)\n                (eq', '0x6000)\n                (eq'),
            ('namedPipe:\nbits = flags & 0x10000', 'namedPipe:\nbits = flags & 0x10200',
             '0x10000)) z\n                  (fifo', '0x10200)) z\n                  (fifo'),
            ('fifoOpen num node flags', 'fifoOpen num node kind',
             'fifo num node flags', 'fifo num node kind'),
            ('fifoOpen num node flags\nreturn err', 'fifoOpen num node flags\nreturn kind',
             'fifo num node flags (fun (x : V) => ret x)', 'fifo num node flags (fun (x : V) => ret kind)'),
        ]
        for old, new, before, after in cases:
            with self.subTest(mutation=new):
                self.assertEqual(code.count(old), 1)
                self.assertEqual(plan.count(before), 1)
                source.write_text(code.replace(old, new))
                flow.write_text(plan.replace(before, after))
                profile.write_bytes(original)
                stale = self.run_tool(*command, check=False)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Open [0-9a-f]{64}$',
                                         b'module Open ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = self.run_tool(*command, check=False)
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, b'declaration TerminalRouteChecked failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)

        # Also require the independent path witnesses to notice a relaxed
        # truncate mask or lookup that no longer honors O_PATH.
        source.write_text(code)
        flow.write_text(plan)
        profile.write_bytes(original)
        for name, old, new, law in [
            ('OpenFlow', 'fifo num node flags (fun (x : V) => ret x)) (ret (wrap z (lit 0x14)))',
             'fifo num node flags (fun (x : V) => ret x)) (ret (wrap z (lit 0x16)))', 'FoEndpointsChecked'),
            ('OpenHowFlow', 'eq kind (lit 0x8000)', 'eq kind (lit 0x1000)', 'FoTruncateChecked'),
            ('OpenFlow', 'eq (band flags (lit 0x200000)) z',
             'eq (band flags (lit 0x80000)) z', 'AnonymousRouteChecked'),
            ('OpenFlow', 'let pathOnly := eq node z',
             'let pathOnly := eq canon z', 'FoHandleChecked'),
        ]:
            with self.subTest(law=law):
                path = self.cwd / (name + '.form')
                data = path.read_text()
                self.assertEqual(data.count(old), 1)
                try:
                    path.write_text(data.replace(old, new))
                    bad = self.run_tool(FORM, '--check', 'FifoOpenLaw.form', check=False)
                    self.assertEqual(bad.returncode, 1)
                    self.assertEqual(bad.stderr, f'declaration {law} failed type checking\n'.encode())
                finally:
                    path.write_text(data)


if __name__ == '__main__':
    unittest.main()
