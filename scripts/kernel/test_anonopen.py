"""Anonymous open admission, lookup routing and repinned guard regressions."""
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
static long acquire(int api, const char *name, unsigned flags, unsigned mode) {
    unsigned long h[] = {flags, mode, 0};
    if (!api) return syscall(2, name, flags, mode);
    if (api == 1) return syscall(257, AT_FDCWD, name, flags, mode);
    return syscall(437, AT_FDCWD, name, h, sizeof h);
}
int main(void) {
    CHECK(!mkdir("owned", 0700));
    int fd = open("owned/item", O_CREAT|O_EXCL|O_WRONLY, 0600);
    CHECK(fd >= 0 && !close(fd));
    CHECK(!symlink("owned", "alias"));
    for (int api = 0; api < 3; ++api) {
        unsigned tmp = O_TMPFILE|O_WRONLY;
        /* Malformed flags must win even over a missing path. */
        ERROR(acquire(api, "missing", tmp & ~O_DIRECTORY, 0600), EINVAL);
        ERROR(acquire(api, "missing", O_TMPFILE, 0600), EINVAL);
        ERROR(acquire(api, "missing", tmp|O_CREAT, 0600), EINVAL);
        ERROR(acquire(api, "missing", tmp, 0600), ENOENT);
        ERROR(acquire(api, "owned/item", tmp, 0600), ENOTDIR);
        ERROR(acquire(api, "alias", tmp|O_NOFOLLOW, 0600), ENOTDIR);
        fd = acquire(api, "alias", tmp, 0777);
        CHECK(fd >= 0 && !close(fd));
        fd = acquire(api, "owned", O_TMPFILE|O_RDWR|O_EXCL|O_NOFOLLOW, 0600);
        CHECK(fd >= 0 && !close(fd));
        fd = acquire(api, "owned", O_PATH|tmp, 0);
        if (api == 2) CHECK(fd == -1 && errno == EINVAL);
        else CHECK(fd >= 0 && fcntl(fd, F_GETFL) == (O_PATH|O_DIRECTORY) && !close(fd));
    }
    ERROR(acquire(2, "owned", O_DIRECTORY, 0600), EINVAL);
    ERROR(acquire(2, "owned", O_TMPFILE|O_RDWR, 010000), EINVAL);
    puts("anonymous open ok");
    return 0;
}
'''
class AnonOpen(unittest.TestCase):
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
        self.assertEqual(output, b'anonymous open ok\n')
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
        how = self.cwd / 'OpenHowFlow.form'
        fields = how.read_text()
        cases = [
            ('NoAtimeChecked', 'if access == 0 goto invalid', 'if access == 1 goto invalid',
             '(band f (lit 0x3)) z invalid', '(band f (lit 0x3)) (lit 0x1) invalid'),
            ('NoAtimeChecked', 'flags & 0x10000\nif bits == 0 goto invalid',
             'flags & 0x20000\nif bits == 0 goto invalid',
             '(band f (lit 0x10000)) z invalid', '(band f (lit 0x20000)) z invalid'),
            ('AnonymousAdmissionChecked', 'invalid:\nerr = 0 -% 22', 'invalid:\nerr = 0 -% 2',
             'let invalid := ret (wrap z (lit 0x16))', 'let invalid := ret (wrap z (lit 0x2))'),
            ('HowScopeChecked', 'v = flags & 0x400040', 'v = flags & 0x40',
             '(band flags (lit 0x400040))', '(band flags (lit 0x40))'),
            ('AnonymousRouteChecked', 'classify:\nbits = flags & 0x400000',
             'classify:\nbits = flags & 0x80', '(band flags (lit 0x400000))', '(band flags (lit 0x80))'),
            ('AnonymousRouteChecked', 'memTemp num node flags mode', 'memTemp num canon flags mode',
             'temporary num node flags mode', 'temporary num canon flags mode'),
            ('AnonymousRouteChecked', 'memTemp num node flags mode\nreturn err',
             'memTemp num node flags mode\nreturn num',
             'temporary num node flags mode (fun (x : V) => ret x)',
             'temporary num node flags mode (fun (x : V) => ret num)'),
        ]
        for law, old, new, before, after in cases:
            with self.subTest(law=law, mutation=new):
                profile.write_bytes(original)
                plan.write_text(flow)
                how.write_text(fields)
                target, data = (how, fields) if law == 'HowScopeChecked' else (plan, flow)
                self.assertEqual(code.count(old), 1)
                self.assertEqual(data.count(before), 1)
                source.write_text(code.replace(old, new))
                target.write_text(data.replace(before, after))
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
                self.assertEqual(failure.stderr, f'declaration {law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
