"""Zero RLIMIT_MEMLOCK, no CAP_IPC_LOCK, and repinned mutations."""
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
#include <stdio.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/resource.h>
#define CHECK(x,e) do { errno=0; long rc=(x); if (rc!=((e)?-1:0) || errno!=(e)) { \
    printf("line %d rc %ld errno %d\n",__LINE__,rc,errno); return 1; } } while (0)
#define LOCK2(a,n,f) syscall(SYS_mlock2,a,(unsigned long)(n),(unsigned long)(f))
#define ALL(f) syscall(SYS_mlockall,(unsigned long)(f))
#define DROP(a,n) syscall(SYS_munlock,a,(unsigned long)(n))
int main(void) {
    struct rlimit r={0,0};
#ifndef GUEST
    CHECK(setrlimit(RLIMIT_MEMLOCK,&r),0);
#endif
    CHECK(getrlimit(RLIMIT_MEMLOCK,&r),0);
    if (r.rlim_cur || r.rlim_max) return 2;
    char *a=mmap(NULL,16384,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (a==MAP_FAILED) return 3;
    *a=42;
    CHECK(mprotect(a+4096,4096,PROT_NONE),0);
    CHECK(munlockall(),0);
    CHECK(mlock(a,16384),EPERM);
    CHECK(mlock(NULL,0),EPERM);
    CHECK(LOCK2(a,4096,0),EPERM);
    CHECK(LOCK2(a+1,8192,1),EPERM);
    CHECK(LOCK2(NULL,0,2),EINVAL);
    CHECK(LOCK2(a,1,0x100000001UL),EPERM);
    for (int i=0;i<=8;i++) CHECK(ALL(i),(!i || i==4 || i>7)?EINVAL:EPERM);
    CHECK(ALL(0x100000001UL),EPERM);
    CHECK(DROP(a+1,16383),0);
    CHECK(DROP(a+4096,1),0);
    CHECK(DROP(NULL,0),0);
    CHECK(DROP((void *)1,0),ENOMEM);
    CHECK(DROP((void *)-4096L,4096),EINVAL);
    CHECK(DROP(NULL,~0UL),0);
    unsigned char v[4]={0};
    CHECK(mincore(a,16384,v),0);
    if (!(v[0]&1) || ((v[1]|v[2]|v[3])&1) || *a!=42) return 4;
    CHECK(munmap(a+8192,4096),0);
    CHECK(DROP(a,8192),0);
    CHECK(DROP(a+4095,4098),ENOMEM);
    CHECK(DROP(a,16384),ENOMEM);
    CHECK(DROP(a+8192,0),0);
    CHECK(DROP(a+8193,0),ENOMEM);
    CHECK(mlock(a+8192,4096),EPERM);
    CHECK(munlockall(),0);
    puts("rangehints ok");
    return 0;
}
'''


class RangeHints(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def compile(self, guest=False):
        binary = self.root / ('guest' if guest else 'native')
        subprocess.run(['cc', '-O2', '-x', 'c', '-DGUEST' if guest else '-UGUEST',
                        '-', '-o', binary], input=PROBE.encode(), check=True, timeout=30)
        return binary

    def native(self):
        proc = subprocess.run([self.compile()], capture_output=True, timeout=30)
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertTrue(proc.stdout.endswith(b'rangehints ok\n'))
        return proc.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        native = self.native()
        binary = self.compile(True)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/rangehints', binary, '--', '/rangehints'],
                                        cwd=self.root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Frame', 'Words', 'ResidencyLaw', 'Architecture', 'ResidencyFlow', 'GuestResidency'):
            shutil.copyfile(HERE / (name + '.form'), self.root / (name + '.form'))
        profile = self.root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'GuestResidency.form', frame],
                                  cwd=self.root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, before, after, plan, altered in (
            ('ArchFlow_rangeHintsCall', 'nr == 149', 'nr == 148', None, None),
            ('RangePolicyGuard', 't > 1 goto invalid', 't > 2 goto invalid',
             'lt one (low flags)', 'lt (lit 0x2) (low flags)'),
            ('RangePolicyGuard', 't = a & 3', 't = a & 7',
             'band (low a) (lit 0x3)', 'band (low a) (lit 0x7)'),
            ('RangeStartGuard', 't = t + 4095', 't = t + 4094',
             'plus (band a tail) tail', 'plus (band a tail) (lit 0xffe)'),
            ('RangeStartGuard', 'if limit == 0 goto gap', 'if limit == 1 goto gap',
             'eq limit z (ret (wrap z (lit 0xc)))', 'eq limit (lit 0x1) (ret (wrap z (lit 0xc)))'),
            ('RangeStepGuard', 'if t == 0 goto gap\npos = pos', 'if t == 1 goto gap\npos = pos',
             'eq bits z (ret (wrap z (lit 0xc)))', 'eq bits (lit 0x1) (ret (wrap z (lit 0xc)))'),
            ('RangeStepGuard', 'pos = pos + 4096\nif pos < limit goto scan\ndone:',
             'pos = pos + 8192\nif pos < limit goto scan\ndone:',
             'let next := plus pos (lit 0x1000)', 'let next := plus pos (lit 0x2000)'),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                src = (HERE / 'GuestResidency.form').read_text()
                flow = (HERE / 'ResidencyFlow.form').read_text()
                self.assertEqual(src.count(before), 1)
                if plan:
                    self.assertEqual(flow.count(plan), 1)
                    flow = flow.replace(plan, altered)
                (self.root / 'GuestResidency.form').write_text(src.replace(before, after))
                (self.root / 'ResidencyFlow.form').write_text(flow)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module GuestResidency [0-9a-f]{64}$',
                                         b'module GuestResidency ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                expected = f'declaration {declaration} failed type checking\n'.encode()
                self.assertEqual(rejected.stderr, expected)
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
