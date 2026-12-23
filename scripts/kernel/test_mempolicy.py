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
#include <sys/syscall.h>
#define SET(m,p,n) syscall(SYS_set_mempolicy,(long)(m),p,(long)(n))
#define GET(o,p,n,a,f) syscall(SYS_get_mempolicy,o,p,(long)(n),a,(long)(f))
#define BIND(a,l,m,p,n,f) syscall(SYS_mbind,a,(long)(l),(long)(m),p,(long)(n),(long)(f))
#define CHECK(x,e) do { errno=0; long rc=(x); if (rc!=((e)?-1:0) || errno!=(e)) { \
    printf("line %d rc %ld errno %d\n",__LINE__,rc,errno); return 1; } } while (0)
#define QUERY(f,a,m,b) do { int mode=-1; unsigned long mask[]={9,9,9}; \
    CHECK(GET(&mode,mask,128,a,f),0); \
    if (mode!=(m) || mask[0]!=(b) || mask[1] || mask[2]!=9) return __LINE__; \
    printf("%d %d %lu\n",f,mode,mask[0]); } while (0)
int main(void) {
    unsigned long node[]={1,0}, other=2, zero=0;
    void *bad=(void *)1;
    char *a=mmap(NULL,8192,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (a==MAP_FAILED) return 1;
    *a=1;
    QUERY(4,NULL,0,1);
    CHECK(SET(0,NULL,0),0);
    QUERY(0,NULL,0,0);
    CHECK(SET(1,&zero,64),0);
    QUERY(0,NULL,4,0);
    for (int i=1;i<=6;i++) {
        CHECK(SET(i,i==4?NULL:node,128),0);
        QUERY(0,NULL,i,i!=4);
        if (i==3 || i==6) { QUERY(1,NULL,0,1); }
        else CHECK(GET(NULL,NULL,0,NULL,1),EINVAL);
    }
    for (int f=0x4000;f<=0x8000;f*=2) {
        CHECK(SET(f|1,NULL,0),EINVAL);
        CHECK(SET(f|4,NULL,0),EINVAL);
        CHECK(SET(f|3,node,64),0);
        QUERY(0,NULL,f|3,1);
        QUERY(1,NULL,0,1);
    }
    CHECK(SET(0xc002,node,64),EINVAL);
#ifdef GUEST
    CHECK(SET(0x2002,node,64),EOPNOTSUPP);
#endif
    CHECK(SET(2,node,64),0);
    CHECK(SET(0,node,64),EINVAL);
    CHECK(SET(2,NULL,0),EINVAL);
    CHECK(SET(2,&other,64),EINVAL);
    CHECK(SET(4,node,64),EINVAL);
    CHECK(SET(99,NULL,0),EINVAL);
    CHECK(SET(0,&zero,0),EINVAL);
    CHECK(SET(1,bad,64),EFAULT);
    QUERY(0,NULL,2,1);
    QUERY(2,a,0,0);
    QUERY(3,a,0,0);
    CHECK(GET(NULL,NULL,0,a,0),EINVAL);
    CHECK(GET(NULL,node,0,NULL,4),EINVAL);
    CHECK(GET(NULL,NULL,0,NULL,5),EINVAL);
    CHECK(GET(NULL,NULL,0,NULL,8),EINVAL);
    CHECK(GET(bad,NULL,0,NULL,0),EFAULT);
    CHECK(GET(NULL,bad,64,NULL,0),EFAULT);
    CHECK(GET(NULL,NULL,0,bad,2),EFAULT);
    CHECK(BIND(a,8192,0,NULL,0,0),0);
    CHECK(BIND(a,1,0,NULL,0,1),0);
    CHECK(BIND(a+1,1,0,NULL,0,0),EINVAL);
    CHECK(BIND(a,4096,0,NULL,0,8),EINVAL);
    CHECK(BIND(a,4096,2,bad,64,0),EFAULT);
    CHECK(BIND(a,4096,0,node,64,0),EINVAL);
    QUERY(2,a,0,0);
#ifdef GUEST
    CHECK(BIND(a,4096,2,node,64,0),EOPNOTSUPP);
    CHECK(BIND(a,4096,0,NULL,0,2),EOPNOTSUPP);
    CHECK(BIND(a,4096,0,NULL,0,4),EOPNOTSUPP);
#else
    CHECK(BIND(a,4096,2,node,64,0),0);
    int mode=-1;
    CHECK(GET(&mode,NULL,0,a,2),0);
    if (mode!=2) return 2;
#endif
    CHECK(SET(0,NULL,0),0);
    puts("policy ok");
    return 0;
}
'''


class MemPolicy(unittest.TestCase):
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
        self.assertTrue(proc.stdout.endswith(b'policy ok\n'))
        return proc.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        native = self.native()
        binary = self.compile(True)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/policy', binary, '--', '/policy'],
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
            ('ArchFlow_numaCall', 'store64 t r 504', 'store64 t r 496', None, None),
            ('ArchFlow_numaInput_scan', 'pos = pos + 8', 'pos = pos + 16', None, None),
            ('ArchFlow_numaBind', 'flags > 1', 'flags > 2', None, None),
            ('NumaTailSafe', 'ok != 0 goto bad', 'ok != 1 goto bad',
             'read64 pos z (fun (v : V) => eq v z', 'read64 pos z (fun (v : V) => eq v (lit 0x1)'),
            ('NumaInputSafe', 'word > 1', 'word > 2',
             'lt (lit 0x1) word bad', 'lt (lit 0x2) word bad'),
            ('NumaOutputSafe', 'count < 2', 'count < 1',
             'lt count (lit 0x2) done', 'lt count (lit 0x1) done'),
            ('NumaOutputSafe', 'userOk ptr n 1', 'userOk ptr n 0',
             'user ptr n (lit 0x1)', 'user ptr n (lit 0x0)'),
            ('NumaRangeSafe', 'mode != 0 goto unsupported', 'mode != 1 goto unsupported',
             'eq mode z (lt next', 'eq mode (lit 0x1) (lt next'),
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
