"""Linux comparison with successful setters compiled only for guest use."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(p) do { if (!(p)) { printf("failed %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define EXPECT(e, ...) do { errno = 0; long r = syscall(__VA_ARGS__); CHECK((e) ? (r == -1 && errno == (e)) : !r); } while (0)
struct attr {
    unsigned size, policy;
    unsigned long flags;
    int nice;
    unsigned priority;
    unsigned long runtime, deadline, period;
    unsigned min, max;
    unsigned long tail;
};
int main(void) {
    struct attr a;
    for (unsigned n = 48; n <= 64; ++n) {
        memset(&a, 0xa5, sizeof a);
        EXPECT(0, SYS_sched_getattr, 0, &a, n, 0);
        CHECK(a.size == (n > 56 ? 56 : n));
        for (unsigned i = a.size; i < n; ++i) CHECK(!((unsigned char *)&a)[i]);
        for (unsigned i = n; i < sizeof a; ++i) CHECK(((unsigned char *)&a)[i] == 0xa5);
        printf("%u ", a.size);
    }
    puts("");
    int p = 1;
    unsigned long mask = 0, lim[2], old[2], invalid[2] = {2, 1};
    EXPECT(EINVAL, SYS_setpriority, 3, 0, 0);
    EXPECT(ESRCH, SYS_setpriority, 0, 0x7fffffff, 0);
    EXPECT(EINVAL, SYS_sched_setparam, -1, &p);
    EXPECT(EINVAL, SYS_sched_setparam, 0, NULL);
    EXPECT(EFAULT, SYS_sched_setparam, 0, (void *)1);
    EXPECT(EINVAL, SYS_sched_setscheduler, 0, 0, &p);
    EXPECT(EINVAL, SYS_sched_setscheduler, 0, -1, &p);
    EXPECT(ESRCH, SYS_sched_setscheduler, 0x7fffffff, 0, &p);
    EXPECT(EINVAL, SYS_sched_setaffinity, 0, 8, &mask);
    EXPECT(EFAULT, SYS_sched_setaffinity, 0, 8, (void *)1);
    EXPECT(EINVAL, SYS_sched_getattr, 0, &a, 47, 0);
    EXPECT(EINVAL, SYS_sched_getattr, 0, &a, 4097, 0);
    EXPECT(EINVAL, SYS_sched_getattr, 0, &a, 56, 1);
    EXPECT(EINVAL, SYS_sched_getattr, 0, NULL, 56, 0);
    EXPECT(EFAULT, SYS_sched_getattr, 0, (void *)1, 56, 0);
    EXPECT(ESRCH, SYS_sched_getattr, 0x7fffffff, &a, 56, 0);
    EXPECT(EINVAL, SYS_sched_setattr, 0, &a, 1);
    EXPECT(EFAULT, SYS_sched_setattr, 0, (void *)1, 0);
    a.size = 47;
    EXPECT(E2BIG, SYS_sched_setattr, 0, &a, 0);
    CHECK(a.size == 56);
    a.size = 64;
    a.tail = 1;
    EXPECT(E2BIG, SYS_sched_setattr, 0, &a, 0);
    CHECK(a.size == 56);
    EXPECT(EINVAL, SYS_setrlimit, 7, invalid);
    EXPECT(EFAULT, SYS_setrlimit, 7, NULL);
    EXPECT(EINVAL, SYS_getrlimit, 16, lim);
    EXPECT(EFAULT, SYS_prlimit64, 0, 7, NULL, (void *)1);
    for (int i = 0; i < 16; ++i) {
        if (i == 11) continue;  // no per-UID queued-signal accounting
        EXPECT(0, SYS_getrlimit, i, lim);
        EXPECT(0, SYS_prlimit64, 0, i, NULL, old);
        CHECK(lim[0] <= lim[1] && !memcmp(lim, old, sizeof lim));
#ifdef GUEST_ONLY
        EXPECT(0, SYS_setrlimit, i, lim);
        EXPECT(0, SYS_prlimit64, 0, i, lim, old);
        CHECK(lim[0] == lim[1] && !memcmp(lim, old, sizeof lim));
        if (i < 3 || i == 5 || i == 9 || i == 10 || i == 15) CHECK(lim[0] == ~0UL);
        if (i == 3) CHECK(lim[0] == 8388608);
        if (i == 7) CHECK(lim[0] == 256);
#endif
    }
#ifdef GUEST_ONLY
    p = 0;
    EXPECT(0, SYS_setpriority, 0, 0, 0);
    EXPECT(EACCES, SYS_setpriority, 0, 0, -1);
    EXPECT(EOPNOTSUPP, SYS_setpriority, 0, 0, 1);
    EXPECT(0, SYS_sched_setparam, 0, &p);
    EXPECT(0, SYS_sched_setscheduler, 0, 0, &p);
    EXPECT(EOPNOTSUPP, SYS_sched_setscheduler, 0, 3, &p);
    p = 1;
    EXPECT(EPERM, SYS_sched_setscheduler, 0, 1, &p);
    CHECK(syscall(SYS_sched_getaffinity, 0, 8, &mask) == 8);
    CHECK(mask == 1 || mask == 3);
    EXPECT(0, SYS_sched_setaffinity, 0, 1, &mask);
    int subset = mask == 3 ? EOPNOTSUPP : EINVAL;
    mask = 2;
    EXPECT(subset, SYS_sched_setaffinity, 0, 1, &mask);
    EXPECT(0, SYS_sched_getattr, 0, &a, 56, 0);
    CHECK(!a.policy && !a.nice && !a.priority && !a.flags && a.runtime == 10000000);
    CHECK(!a.min && a.max == 1024 && !a.deadline && !a.period);
    EXPECT(0, SYS_sched_setattr, 0, &a, 0);
    a.size = 64;
    a.tail = 0;
    EXPECT(0, SYS_sched_setattr, 0, &a, 0);
    a.nice = -1;
    EXPECT(EPERM, SYS_sched_setattr, 0, &a, 0);
    a.nice = 1;
    EXPECT(EOPNOTSUPP, SYS_sched_setattr, 0, &a, 0);
    a.flags = 128;
    EXPECT(EINVAL, SYS_sched_setattr, 0, &a, 0);
    EXPECT(EOPNOTSUPP, SYS_getrlimit, 11, lim);
    lim[0] = 255; lim[1] = 256;
    EXPECT(EOPNOTSUPP, SYS_setrlimit, 7, lim);
    lim[1] = 257;
    EXPECT(EPERM, SYS_prlimit64, 0, 7, lim, NULL);
#endif
    puts("scheduler ABI");
    return 0;
}
'''


class SchedulerABI(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def compile_probe(self, *flags):
        binary = self.cwd / 'scheduler'
        subprocess.run(['cc', '-O2', '-Wall', *flags, '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def reference(self):
        result = subprocess.run([self.compile_probe()], cwd=self.cwd,
                                capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertTrue(result.stdout.endswith(b'scheduler ABI\n'))
        return result.stdout

    def test_native(self):
        self.reference()

    def test_guest(self):
        native = self.reference()
        binary = self.compile_probe('-DGUEST_ONLY')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/scheduler', binary, '--', '/scheduler'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        frame = self.cwd / 'frame'
        profile = self.cwd / 'Architecture.form'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Platform.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        initial = check()
        self.assertEqual(initial.returncode, 0, initial.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, law, body, plan in (
            ('Pin', 'OnlineMask', ('if bits != 3 goto unsupported', 'if bits != 1 goto unsupported'),
             ('eq online (lit 0x3) done', 'eq online (lit 0x1) done')),
            ('Policy', 'FixedPolicy', ('if nice != 0 goto unsupported', 'if nice != 1 goto unsupported'),
             ('eq nice z (eq flags', 'eq nice one (eq flags')),
            ('Limit_compare', 'ImmutableLimit', ('if soft != ceiling', 'if hard != ceiling'),
             ('eq soft cap (output cap)', 'eq hard cap (output cap)')),
            ('Tune', 'AttributeInput', ('if size < 48 goto big', 'if size < 47 goto big'),
             ('lt n min big', 'lt n (lit 0x2f) big')),
            ('Attr', 'AttributeExtent', ('userOk ptr size 1', 'userOk ptr 48 1'),
             ('probe ptr size one', 'probe ptr (lit 0x30) one')),
            ('Attr', 'AttributeExtent', ('if size < 54 goto done', 'if size < 53 goto done'),
             ('lt n (lit 0x36) done', 'lt n (lit 0x35) done')),
        ):
            with self.subTest(guard=body[0]):
                for module, changes, failure in (
                    ('Platform', body, 'ArchFlow_platform' + segment),
                    ('PlatformFlow', plan, law + 'Checked'),
                ):
                    if module == 'Platform':
                        shutil.copyfile(HERE / 'PlatformFlow.form', self.cwd / 'PlatformFlow.form')
                    source = HERE / (module + '.form')
                    text = source.read_text()
                    self.assertEqual(text.count(changes[0]), 1)
                    (self.cwd / source.name).write_text(text.replace(*changes))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(rb'(?m)^module Platform [0-9a-f]{64}$',
                                             b'module Platform ' + digest[1], profile.read_bytes())
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {failure} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
