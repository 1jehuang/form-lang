"""Compare ppoll/pselect6 temporary masks with native Linux, including sigreturn."""
import os
import re
import shutil
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <poll.h>
#include <sys/eventfd.h>
#include <sys/syscall.h>
#include <unistd.h>
#define BIT(s) (1UL << ((s)-1))
#define CHECK(c) do { if (!(c)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
#define MASK(p,q) syscall(SYS_rt_sigprocmask, SIG_SETMASK, p, q, 8UL)
static long probe(long nr, int fd, long *t, void *mask, long size) {
    if (nr == SYS_ppoll) {
        struct pollfd p = {fd, POLLIN, 0};
        long r = syscall(nr, &p, 1, t, mask, size);
        return r == 1 && p.revents != POLLIN ? -2 : r;
    }
    unsigned long pair[] = {(unsigned long)mask, size};
    unsigned long in = 1UL << fd, except = in;
    long r = syscall(nr, fd+1, &in, NULL, &except, t, pair);
    return r == 1 && (in != (1UL << fd) || except) ? -2 : r;
}
#define WAIT(t,p,z) probe(nr, fd, t, p, z)
#define ERR(c,e) CHECK((c) == -1 && errno == (e))
static volatile sig_atomic_t seen, during;
static void caught(int sig) {
    unsigned long mask = 0;
    if (MASK(NULL, &mask) == 0 && mask == (BIT(SIGUSR2) | BIT(sig))) during++;
    seen++;
}
static int run(long nr) {
    long wait[2] = {2,0}, shortwait[2] = {0,1000000}, zero[2] = {0};
    unsigned long value = 1;
    unsigned long original = BIT(SIGUSR1) | BIT(SIGALRM), pending = 0, after = 0;
    unsigned long temp = BIT(SIGUSR2) | BIT(SIGSTOP) | BIT(SIGKILL);
    unsigned long keep = temp | BIT(SIGUSR1);
    int fd = eventfd(0, EFD_NONBLOCK);
    CHECK(fd >= 0 && fd < 64 && !MASK(&original, NULL));
    seen = during = 0;
    CHECK(WAIT(zero,NULL,7) == 0);
    ERR(WAIT(wait,&temp,7), EINVAL);
    ERR(WAIT(wait,(void*)1,8), EFAULT);
    if (nr == SYS_pselect6) {
        ERR(syscall(nr, 0, NULL, NULL, NULL, zero, (void*)1), EFAULT);
        unsigned long pair[] = {(unsigned long)&temp, 8};
        ERR(syscall(nr, 1, NULL, NULL, (void*)1, zero, pair), EFAULT);
    } else {
        ERR(syscall(nr, (void*)1, 1, zero, &temp, 8), EFAULT);
    }
    CHECK(!MASK(NULL,&after) && after == original);
    CHECK(kill(getpid(),SIGUSR1) == 0);
    CHECK(WAIT(shortwait,&keep,8) == 0 && !seen);
    CHECK(!MASK(NULL,&after) && after == original);
    CHECK(!syscall(SYS_rt_sigpending,&pending,8UL) && (pending & BIT(SIGUSR1)));
    CHECK(write(fd,&value,8) == 8);
    CHECK(WAIT(wait,&temp,8) == 1);
    CHECK(!seen && !MASK(NULL,&after) && after == original);
    CHECK(read(fd,&value,8) == 8);
    ERR(WAIT(wait,&temp,8), EINTR);
    CHECK(seen == 1 && during == 1 && !MASK(NULL,&after) && after == original);
    CHECK(!syscall(SYS_rt_sigpending,&pending,8UL) && !(pending & BIT(SIGUSR1)));
    wait[0] = 2;
    wait[1] = 0;
    ualarm(50000,0);
    ERR(WAIT(wait,&temp,8), EINTR);
    CHECK(seen == 2 && during == 2 && !MASK(NULL,&after) && after == original);
    CHECK(!close(fd));
    printf("%ld ok\n",nr);
    return 0;
}
int main(void) {
    struct sigaction action = {.sa_handler = caught, .sa_flags = SA_RESTART};
    CHECK(!sigaction(SIGUSR1,&action,NULL) && !sigaction(SIGALRM,&action,NULL));
    return run(271) || run(270);
}
'''


class PollMasks(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'pollmasks'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout), (0, b'271 ok\n270 ok\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_repinned_masks(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Poll', 'PollFlow', 'PollMaskLaw', 'PollHandleLaw',
                         'SelectLaw', 'FdHandleEq', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Poll.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for before, after, op, replacement, law in (
                ('userOk pair 16 0', 'userOk pair 8 0', 'userOk p (lit 0x10) z',
                 'userOk p (lit 0x8) z', 'PollMaskNullChecked'),
                ('if size != 8', 'if size != 7', 'eq size (lit 0x8)',
                 'eq size (lit 0x7)', 'PollMaskNullChecked'),
                ('store64 state current 48', 'store64 state current 56',
                 'write64 state (lit 0x30) current', 'write64 state (lit 0x38) current',
                 'PollMaskNullChecked'),
                ('store64 p 0 40', 'store64 p 0 48', 'write64 state (lit 0x28) z',
                 'write64 state (lit 0x30) z', 'PollUnarmedChecked'),
                ('0xfffffffffffff000', '0xfffffffffffff001', '0xfffffffffffff000',
                 '0xfffffffffffff001', 'PollUnarmedChecked'),
                ('sig = load64 frame Frame_r10', 'sig = load64 frame Frame_r9',
                 None, None, 'ArchFlow_pollMask'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'Poll.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'Poll.form').write_text(source.replace(before, after))
                    plan = (HERE / 'PollFlow.form').read_text()
                    if op:
                        self.assertEqual(plan.count(op), 1)
                        plan = plan.replace(op, replacement)
                    (root / 'PollFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Poll [0-9a-f]{64}$',
                                             b'module Poll ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {law} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/pollmasks', binary, '--', '/pollmasks'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
