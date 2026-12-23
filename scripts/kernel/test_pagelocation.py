"""Single-node Linux comparisons and guest-only explicit refusal cases."""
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
#define CHECK(expr, want) do { errno = 0; long r = (expr); \
    long actual = r == -1 ? -errno : r; \
    if (actual != (want)) { printf("line %d: %ld\n", __LINE__, actual); return 1; } \
    printf("%ld ", actual); } while (0)
#define QUERY(pid,n,p,s,f) syscall(279,pid,n,p,NULL,s,f)
int main(void) {
    char *a = mmap(NULL, 4*4096, 3, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (a == MAP_FAILED) return 2;
    a[0] = a[8192] = 1;
    CHECK(mprotect(a+8192,4096,PROT_NONE),0);
    void *v[18] = {a+3, a+4096, NULL, a+8192, (void *)-1};
    int s[18] = {99};
    CHECK(QUERY(0,18,v,s,0),0);
    for (int i=0;i<18;i++) {
        printf("%d ",s[i]);
        if (s[i] != (i==0 || i==3 ? 0 : i==1 ? -2 : -14)) return 3;
    }
    unsigned char residency = 99;
    CHECK(mincore(a+4096,4096,&residency),0);
    if (residency) return 4;
    CHECK(QUERY(getpid(),1,v,s,2),0);
    CHECK(QUERY(0,0,NULL,NULL,0),0);
    CHECK(QUERY(0,1,NULL,s,0),-EFAULT);
    CHECK(QUERY(0,1,v,a+8192,0),-EFAULT);
    CHECK(QUERY(0,1,v,s,1),-EINVAL);
    void **edge = (void **)(a+8192-16*sizeof(void *));
    for (int i=0;i<16;i++) edge[i]=a;
    s[16]=42;
    CHECK(QUERY(0,17,edge,s,0),-EFAULT);
    if (s[15]!=0 || s[16]!=42) return 5;
    int *last = (int *)(a+8192-sizeof(int));
    *last = 42;
    CHECK(QUERY(0,2,v,last,0),-EFAULT);
    if (*last != 0) return 8;
    unsigned long one=1, zero=0;
    CHECK(syscall(256,getpid(),64,&one,&one),0);
    CHECK(syscall(256,0,64,&zero,&one),0);
    CHECK(syscall(256,0,64,&one,&zero),-EINVAL);
    CHECK(syscall(256,0,64,&one,(void *)1),-EFAULT);
    CHECK(syscall(450,a,4096,0,0),-ENOENT);
    CHECK(syscall(450,a,0,0,0),0);
    CHECK(syscall(450,a+1,1,0,0),-EINVAL);
    CHECK(syscall(450,a,1,1,0),-EINVAL);
    CHECK(syscall(450,a,1,0,1),-EINVAL);
#ifdef GUEST
    if (syscall(279,0,1,v,&zero,s,0)!=-1 || errno!=EOPNOTSUPP) return 6;
    if (QUERY(-1,1,v,s,0)!=-1 || errno!=ESRCH) return 7;
#endif
    puts("location ok");
    return 0;
}
'''


class PageLocation(unittest.TestCase):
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
        self.assertTrue(proc.stdout.endswith(b'location ok\n'))
        return proc.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        native = self.native()
        binary = self.compile(True)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/location', binary, '--', '/location'],
                                        cwd=self.root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Frame', 'Words', 'NumaLaw', 'Architecture', 'NumaFlow', 'Numa'):
            shutil.copyfile(HERE / (name + '.form'), self.root / (name + '.form'))
        profile = self.root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Numa.form', frame],
                                  cwd=self.root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, before, after, plan, altered in (
            ('ArchFlow_numaCall', 'op == 279', 'op == 280', None, None),
            ('ArchFlow_numaMigrate', 'numaInput new count', 'numaInput old count', None, None),
            ('ArchFlow_numaMove', 'nodes != 0', 'nodes != 1', None, None),
            ('ArchFlow_numaHome', 'node != 0', 'node != 1', None, None),
            ('NumaLocationSafe', '0x000ffffffffff000', '0x000fffffffffe000',
             '0xffffffffff000', '0xfffffffffe000'),
            ('NumaLocationSafe', 'residencyLeaf va\nif bits == 0 goto hole', 'residencyLeaf va\nif bits == 1 goto hole',
             'eq bits z hole', 'eq bits (lit 0x1) hole'),
            ('NumaPublishSafe', 'userOk pages 8 0', 'userOk pages 4 0',
             'user pages (lit 0x8)', 'user pages (lit 0x4)'),
            ('NumaPublishSafe', 't = call userOk out n 1', 't = call userOk out n 0',
             'user out size (lit 0x1)', 'user out size (lit 0x0)'),
            ('NumaPrefixSafe', 'ok = call userOk out n 1', 'ok = call userOk out n 0',
             'user out n (lit 0x1)', 'user out n (lit 0x0)'),
            ('NumaPublishSafe', 'n < 64', 'n < 68',
             'lt size (lit 0x40)', 'lt size (lit 0x44)'),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                src = (HERE / 'Numa.form').read_text()
                flow = (HERE / 'NumaFlow.form').read_text()
                self.assertEqual(src.count(before), 1)
                if plan:
                    self.assertEqual(flow.count(plan), 1)
                    flow = flow.replace(plan, altered)
                (self.root / 'Numa.form').write_text(src.replace(before, after))
                (self.root / 'NumaFlow.form').write_text(flow)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Numa [0-9a-f]{64}$',
                                         b'module Numa ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                expected = f'declaration {declaration} failed type checking\n'.encode()
                self.assertEqual(rejected.stderr, expected)
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
