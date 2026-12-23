"""Linux x86-64 path operations and extensible open ABI."""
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
static unsigned long h[512];
static const char path[] = "how.data";
static long attempt(const void *ptr, unsigned long n) {
    return syscall(437, AT_FDCWD, path, ptr, n);
}
#define ERROR(expr, code) do { if ((expr) != -1 || errno != (code)) return __LINE__; } while (0)
int main(int argc, char **argv) {
    (void)argv;
    ERROR(attempt(h, 23), EINVAL);
    ERROR(attempt(h, 4097), E2BIG);
    ERROR(attempt((void *)1, 24), EFAULT);
    h[0] = (1UL << 48) | O_CREAT;
    ERROR(attempt(h, 24), EINVAL);
    h[0] = 0; h[1] = 0600;
    ERROR(attempt(h, 24), EINVAL);
    h[0] = O_CREAT; h[1] = 010000;
    ERROR(attempt(h, 24), EINVAL);
    h[1] = 0600; h[2] = 64;
    ERROR(attempt(h, 24), EINVAL);
    h[2] = 24;
    ERROR(attempt(h, 24), EINVAL);
    if (argc > 1) {
        h[2] = 1;
        ERROR(attempt(h, 24), EOPNOTSUPP);
    }
    h[2] = 0; h[3] = 1;
    ERROR(attempt(h, 25), E2BIG);
    h[3] = 0; h[511] = 1UL << 56;
    ERROR(attempt(h, 4096), E2BIG);
    h[511] = 0; h[0] = O_CREAT | O_EXCL | O_RDWR | O_CLOEXEC;
    long fd = attempt(h, 4096);
    if (fd < 0 || fcntl(fd, F_GETFD) != FD_CLOEXEC || write(fd, "abc", 3) != 3) return __LINE__;
    ERROR(syscall(76, path, -1L), EINVAL);
    ERROR(syscall(76, "missing", 2L), ENOENT);
    ERROR(syscall(76, ".", 0L), EISDIR);
    ERROR(syscall(452, AT_FDCWD, path, 0777, 2), EINVAL);
    if (syscall(76, path, 1L) || syscall(76, path, 2L) ||
        syscall(452, AT_FDCWD, path, 0640, 0) || close(fd)) return __LINE__;
    h[0] = h[1] = 0; h[3] = 1;
    fd = attempt(h, 24);
    struct stat st;
    char data[3];
    if (fd < 0 || fstat(fd, &st) || read(fd, data, 3) != 2 || data[0] != 'a' || data[1] ||
        (st.st_mode & 0777) != 0640 || close(fd)) return __LINE__;
    puts("openhow ok");
    return 0;
}
'''


class OpenHow(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=45)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(output, b'openhow ok\n')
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
        code = source.read_bytes()

        def check():
            return self.run_tool(FORM, '--proof-frame', 'Open.form', frame, check=False)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('openHowCall', b'v = call userOk c d 0', b'v = call userOk c 24 0'),
            ('openHowCall_fields', b'v = policy & 33', b'v = policy & 32'),
            ('openHowCall_fields', b'if flags > 0xffffffff goto invalid', b'if flags > 0xffffffffffffffff goto invalid'),
            ('openHowCall', b'result = call fdResize node b', b'result = call fdResize node 0'),
            ('openHowCall', b'result = call fdMode 268 dir b c', b'result = call fdMode 268 dir b d'),
            ('openHowCall_tail', b'if v != 0 goto big', b'if v == 0 goto big'),
            ('skip', b'n = n + 1', b'n = n + 2'),
        ]
        prefix, body = code.split(b'proc openHowCall frame')
        body, end, suffix = body.partition(b'\nend\n')
        self.assertTrue(end)
        plan = self.cwd / 'OpenHowFlow.form'
        flow = plan.read_bytes()
        law = self.cwd / 'OpenHowLaw.form'
        proof = law.read_bytes()
        for segment, before, after in cases:
            with self.subTest(segment=segment, mutation=after):
                self.assertEqual(body.count(before), 1)
                source.write_bytes(prefix + b'proc openHowCall frame' + body.replace(before, after) + end + suffix)
                failed = 'ArchFlow_' + segment
                if segment == 'skip':
                    # Coordinated implementation and plan change must fail the law.
                    self.assertEqual(flow.count(b'plus n (lit 0x1)'), 1)
                    plan.write_bytes(flow.replace(b'plus n (lit 0x1)', b'plus n (lit 0x2)'))
                    # Adapt both proof terms' intermediate step, but neither claim.
                    law.write_bytes(proof.replace(b'let next := scan dir b c d (plus n (lit 0x1))',
                                                  b'let next := scan dir b c d (plus n (lit 0x2))'))
                    failed = 'HowTailAdvanceChecked'
                else:
                    plan.write_bytes(flow)
                    law.write_bytes(proof)
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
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
