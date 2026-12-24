"""x86-64 Linux private futex2 ABI and repinned proof controls."""
import os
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
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) _exit(__LINE__); } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
#define PRIV 130u
struct item { unsigned long val; unsigned *word; unsigned flags, reserved; };
_Static_assert(sizeof(struct item)==24, "waitv layout");
static unsigned a,b,c;
static struct item v[] = {{0,&a,PRIV,0},{0,&b,PRIV,0}};
static struct item q[] = {{0,&b,PRIV,0},{0,&c,PRIV,0}};
static long wake(unsigned *p, unsigned long mask, int count) {
    return syscall(454,p,mask,count,PRIV);
}
static void *waiter(void *arg) {
    long mode=(long)arg;
    struct timespec until;
    CHECK(!clock_gettime(CLOCK_MONOTONIC,&until));
    until.tv_sec+=10;
    if (mode==0) CHECK(syscall(449,v,2,0,&until,1)==1);
    if (mode==1) CHECK(syscall(455,&b,0,2,PRIV,&until,1)==0);
    if (mode==2) CHECK(syscall(202,&b,128,0,&(struct timespec){10,0},0,0)==0);
    if (mode==3) CHECK(syscall(449,v,2,0,NULL,1)==1);
    return NULL;
}
int main(void) {
    struct timespec zero={0},bad={0,1000000000};
    ERR(syscall(449,v,0,0,NULL,1),EINVAL);
    ERR(syscall(449,v,129,0,NULL,1),EINVAL);
    ERR(syscall(449,v,2,1,NULL,1),EINVAL);
    ERR(syscall(449,(void*)-8,2,0,NULL,1),EFAULT);
    ERR(syscall(449,v,2,0,&zero,2),EINVAL);
    ERR(syscall(449,v,2,0,&zero,1),ETIMEDOUT);
    v[1].reserved=1;
    ERR(syscall(449,v,2,0,&zero,1),EINVAL);
    v[1].reserved=0;
    v[1].val=1;
    ERR(syscall(449,v,2,0,NULL,1),EAGAIN);
    v[1].val=0;
    ERR(syscall(455,&a,1,2,PRIV,NULL,1),EAGAIN);
    ERR(syscall(455,&a,0,2,PRIV,&bad,1),EINVAL);
    ERR(syscall(455,&a,0,2,PRIV,&zero,1),ETIMEDOUT);
    ERR(syscall(455,&a,0,0,PRIV,NULL,1),EINVAL);
    ERR(syscall(455,(char*)&a+1,0,1,PRIV,NULL,1),EINVAL);
    ERR(syscall(455,(void*)-4,0,1,PRIV,NULL,1),EFAULT);
    ERR(wake(&b,0,1),EINVAL);
    ERR(wake(&b,1UL<<32,1),EINVAL);
    CHECK(wake(&b,1,1)==0);
    q[0].val=1;
    ERR(syscall(456,q,0,0,1),EAGAIN);
    q[0].val=0;
    ERR(syscall(456,q,1,0,1),EINVAL);
    ERR(syscall(456,q,0,0,-1),EINVAL);
    struct timespec until;
    CHECK(!clock_gettime(CLOCK_MONOTONIC,&until));
    until.tv_nsec+=20000000;
    if (until.tv_nsec>=1000000000) { until.tv_nsec-=1000000000; until.tv_sec++; }
    ERR(syscall(455,&a,0,1,PRIV,&until,1),ETIMEDOUT);
    for (long mode=0;mode<4;mode++) {
        pthread_t t;
        CHECK(!pthread_create(&t,NULL,waiter,(void*)mode));
        // Actual queue membership is the handshake, not a delay or ready flag.
        for (;;) {
            long rc=mode<2 ? syscall(456,q,0,0,1) :
                    mode==2 ? wake(&b,1,1) : syscall(202,&b,129,1,0,0,0);
            if (rc==1) break;
            CHECK(rc==0);
            sched_yield();
        }
        if (mode<2) {
            CHECK(wake(&b,2,1)==0);
            CHECK(wake(&c,2,0)==0);
            if (mode==1) CHECK(wake(&c,1,1)==0);
            CHECK(wake(&c,2,1)==1);
        }
        CHECK(!pthread_join(t,NULL));
CHECK(wake(&a,1,1)==0);
    }
    puts("futex2 private ok");
}
'''


class FutexV(unittest.TestCase):
    def test_linux_abi(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            binary = Path(tmp) / 'futexv'
            subprocess.run(['cc', '-O2', '-pthread', '-x', 'c', '-', '-o', binary],
                           input=PROBE.encode(), check=True, timeout=30)
            native = subprocess.run([binary], cwd=tmp, capture_output=True, timeout=30)
            self.assertEqual((native.returncode, native.stdout), (0, b'futex2 private ok\n'))
            for backend in ('--kvm', '--tcg'):
                with self.subTest(backend=backend):
                    guest = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                            '--elf', '/futexv', binary, '--', '/futexv'],
                                           cwd=tmp, stdin=subprocess.DEVNULL,
                                           capture_output=True, timeout=60)
                    self.assertEqual((guest.returncode, guest.stdout),
                                     (0, b'Form Kernel: x86_64\n' + native.stdout +
                                      b'\nForm Kernel: exit 0x0 \n'), guest.stderr)

    def test_shadow_extent(self):
        source = (HERE / 'Futex.form').read_text()
        self.assertEqual(re.findall(r'(?m)^space fxVectors (\d+)$', source), [str(256 * 256)])

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Futex', 'FutexFlow', 'FutexLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Futex.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, plan, changed in (
                ('FxScanSafe', 'if i >= 256 goto done', 'if i >= 64 goto done',
                 'lt index (lit 0x100)', 'lt index (lit 0x40)'),
                ('FxLookupSafe', 'if slot >= 256 goto miss', 'if slot >= 257 goto miss',
                 'lt slot (lit 0x100)', 'lt slot (lit 0x101)'),
                ('FxLookupSafe', 'v = slot << 8', 'v = slot << 7',
                 'shl slot (lit 0x8)', 'shl slot (lit 0x7)'),
                ('FxSpanSafe', 'if slot >= 256 goto fault', 'if slot >= 255 goto fault',
                 '0xd)) (lit 0x100)', '0xd)) (lit 0xff)'),
                ('FxSpanSafe', 'p = slot << 8', 'p = slot << 7',
                 '0xd)) (lit 0x8)', '0xd)) (lit 0x7)'),
                ('ArchFlow_fxScan_scan', 'store64 t index 368', 'store64 t 0 368', '', ''),
                ('ArchFlow_fxVector_copy', 'store64 p word', 'store64 p val', '', ''),
                ('FxSpanSafe', 'if n > 32 goto unsupported', 'if n > 33 goto unsupported',
                 'lt (lit 0x20) n\n    (ret (lit 0xffffffffffffffa1))',
                 'lt (lit 0x21) n\n    (ret (lit 0xffffffffffffffa1))'),
                ('FxComparisonSafe', 'if v == 0 goto fault\nv = load32 word',
                 'if v == 1 goto fault\nv = load32 word', 'eq v3 (lit 0x0)\n          (ret',
                 'eq v3 (lit 0x1)\n          (ret'),
                ('FxSelectionSafe', 'if v == word goto match', 'if v == target goto match',
                 'eq v8 word', 'eq v8 target'),
                ('FxPublicationSafe', 'if deadline <= now goto expired\nt = call taskSelf',
                 'if deadline <= mask goto expired\nt = call taskSelf',
                 'lt now0 deadline', 'lt mask deadline'),
            ):
                with self.subTest(declaration=declaration):
                    profile.write_bytes(pinned)
                    source = (HERE / 'Futex.form').read_text()
                    flow = (HERE / 'FutexFlow.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    if plan:
                        self.assertEqual(flow.count(plan), 1)
                    (root / 'Futex.form').write_text(source.replace(before, after))
                    (root / 'FutexFlow.form').write_text(flow.replace(plan, changed))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Futex [0-9a-f]{64}$',
                                             b'module Futex ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
