"""Unprivileged x86-64 clock-control ABI and coordinated proof regressions."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = FORM.parent / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/timex.h>
#include <unistd.h>
_Static_assert(sizeof(struct timex) == 208, "native x86-64 only");
#define CHECK(expr) do { if (!(expr)) { printf("failure %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(call, code) CHECK((call) == -1 && errno == (code))
static const struct timex readonly;
int main(int argc, char **argv) {
    struct { long left; struct timex q; long right; } box;
    struct timex *q = &box.q;
    for (int i = 0; i < 4; ++i) {
        struct timeval before, after;
        memset(&box, 0x55, sizeof box);
        unsigned mode = (i & 1) ? ADJ_OFFSET_SS_READ : 0;
        q->modes = mode;
        CHECK(!syscall(SYS_gettimeofday, &before, 0L));
        long result = i < 2 ? syscall(SYS_adjtimex, q) : syscall(SYS_clock_adjtime, 0L, q);
        CHECK(!syscall(SYS_gettimeofday, &after, 0L));
        CHECK(result >= 0 && result <= TIME_ERROR && q->modes == mode);
        CHECK(box.left == 0x5555555555555555L && box.right == box.left);
        CHECK(before.tv_sec <= q->time.tv_sec && q->time.tv_sec <= after.tv_sec);
        CHECK(q->time.tv_usec >= 0 && q->time.tv_usec < ((q->status & STA_NANO) ? 1000000000 : 1000000));
        CHECK(q->tick > 0);
        if (argc == 2) {
            struct timex expected;
            memset(&expected, 0, sizeof expected);
            expected.modes = mode;
            expected.status = STA_UNSYNC;
            expected.precision = expected.tick = 10000;
            expected.time = q->time;
            CHECK(result == TIME_ERROR && q->time.tv_usec % 10000 == 0);
            CHECK(!memcmp(q, &expected, sizeof expected));
        }
    }
    FAIL(syscall(SYS_adjtimex, &readonly), EFAULT);
    FAIL(syscall(SYS_adjtimex, 1L), EFAULT);
    FAIL(syscall(SYS_clock_adjtime, 12L, 1L), EFAULT);
    FAIL(syscall(SYS_clock_adjtime, 12L, q), EINVAL);
    FAIL(syscall(SYS_clock_adjtime, 1L, q), EOPNOTSUPP);
    memset(q, 0, sizeof *q);
    q->modes = 0x8000;
    FAIL(syscall(SYS_adjtimex, q), EINVAL);
    q->modes = ADJ_OFFSET_SINGLESHOT;
    FAIL(syscall(SYS_clock_adjtime, 0L, q), EPERM);
    q->modes = ADJ_FREQUENCY;
    struct timex original = *q;
    FAIL(syscall(SYS_adjtimex, q), EPERM);
    CHECK(!memcmp(q, &original, sizeof original));
    FAIL(syscall(SYS_clock_settime, 1L, 1L), EINVAL);
    FAIL(syscall(SYS_clock_settime, 0L, 1L), EFAULT);
    FAIL(syscall(SYS_settimeofday, 1L, 0L), EFAULT);
    FAIL(syscall(SYS_settimeofday, 0L, 1L), EFAULT);
    long stamp[] = {0, 1000000000};
    FAIL(syscall(SYS_clock_settime, 0L, stamp), EINVAL);
    stamp[1] = 1000000;
    FAIL(syscall(SYS_settimeofday, stamp, 1L), EINVAL);
    stamp[1] = 0;
    stamp[0] = -1;
    FAIL(syscall(SYS_clock_settime, 0L, stamp), EINVAL);
    FAIL(syscall(SYS_settimeofday, stamp, 0L), EINVAL);
    stamp[0] = 1;
    FAIL(syscall(SYS_clock_settime, 0L, stamp), EPERM);
    FAIL(syscall(SYS_settimeofday, stamp, 0L), EPERM);
    FAIL(syscall(SYS_settimeofday, 0L, 0L), EPERM);
    puts("clock queries and refusals ok");
}
'''


class ClockControl(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        # Fresh non-setuid binary without file capabilities. Never run with CAP_SYS_TIME.
        caps = dict(line.split(':', 1) for line in Path('/proc/self/status').read_text().splitlines())
        if 0 in os.getresuid() or any(int(caps[k], 16) & (1 << 25)
                                      for k in ('CapEff', 'CapPrm', 'CapAmb')):
            self.skipTest('requires unprivileged Linux without CAP_SYS_TIME')
        binary = self.cwd / 'clockcontrol'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        out = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual((out.returncode, out.stdout), (0, b'clock queries and refusals ok\n'), out.stderr)
        return binary, out.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                out = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/clockcontrol', binary, '--', '/clockcontrol', 'guest'],
                                     cwd=self.cwd, stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((out.returncode, out.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native + b'\nForm Kernel: exit 0x0 \n'), out.stderr)

    def test_repinned_guards(self):
        for file in HERE.glob('*.form'):
            shutil.copyfile(file, self.cwd / file.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', module + '.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        def change(name, old, new):
            text = (HERE / name).read_text()
            self.assertEqual(text.count(old), 1)
            (self.cwd / name).write_text(text.replace(old, new))

        for module, cases in (
            ('Platform', (
                ('ArchFlow_platformCall_rest', 'if nr == 159 goto adjtime', 'if nr == 158 goto adjtime'),
                ('ArchFlow_platformCall_rest', 'platformClockAdjust id b', 'platformClockAdjust id a'),
                ('ArchFlow_platformCall_rest', 'platformClockSet nr a b', 'platformClockSet nr b a'),
            )),
            ('ClockControl', (
                ('ArchFlow_platformClockAdjust', 'store64 p sec 72', 'store64 p sec 80'),
                ('ArchFlow_platformClockSet', 'userOk b 8 0', 'userOk b 4 0'),
                ('TimexGuardChecked', 'userOk p 208 1', 'userOk p 208 0', 'check one', 'check z'),
                ('TimexGuardChecked', 'store64 p 10000 56', 'store64 p 10000 48',
                 'write64 p (lit 0x38) tick', 'write64 p (lit 0x30) tick'),
                ('TimexGuardChecked', 'mode != 40961', 'mode != 32769', '0xa001', '0x8001'),
                ('TimexGuardChecked', 'x % 100', 'x % 101', 'rem t (lit 0x64)', 'rem t (lit 0x65)'),
                ('TimexGuardChecked', 'store32 p 64 40', 'store32 p 32 40', '0x40)', '0x20)'),
                ('ClockSetterChecked', '8277292036 goto invalid\ndenied:\nx = 0 -% 1',
                 '8277292036 goto invalid\ndenied:\nx = 0 -% 0',
                 'let denied := fail (lit 0x1)', 'let denied := fail (lit 0x0)'),
                ('ClockSetterChecked', 'x >= 1000000000', 'x >= 1000000001', '0x3b9aca00', '0x3b9aca01'),
                ('ClockSetterChecked', 'userOk a 16 0', 'userOk a 8 0', 'userOk b 16 0', 'userOk b 8 0',
                 'check p (lit 0x10)', 'check p (lit 0x8)'),
            )),
        ):
            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, old, new, *plan in cases:
                with self.subTest(mutation=new):
                    source = module + '.form'
                    flow = module + 'Flow.form'
                    change(source, old, new)
                    if len(plan) == 4:
                        path = self.cwd / source
                        path.write_text(path.read_text().replace(plan[0], plan[1]))
                    if plan:
                        change(flow, *plan[-2:])
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    prefix = b'module ' + module.encode() + b' '
                    updated, count = re.subn(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$', prefix + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
                profile.write_bytes(pinned)
                for name in (source, flow):
                    shutil.copyfile(HERE / name, self.cwd / name)


if __name__ == '__main__':
    unittest.main()
