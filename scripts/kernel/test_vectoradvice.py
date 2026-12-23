"""Self pidfd process_madvise comparison and independently repinned safety laws."""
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
#include <sys/mman.h>
#include <sys/uio.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n",__LINE__,errno); return 1; } } while (0)
#define ERR(x,e) do { errno=0; CHECK((x)==-1 && errno==(e)); } while (0)
#define CALL(d,v,n,m,f) syscall(440,(long)(d),(v),(unsigned long)(n),(long)(m),(long)(f))
#define DROP(n) CALL(fd,v,n,MADV_DONTNEED,0)
static struct iovec v[1024];
int main(void) {
    const long p=4096;
    char *a=mmap(0,6*p,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    CHECK(a!=MAP_FAILED);
    int fd=syscall(434,getpid(),0UL);
    CHECK(fd>=0);
    CHECK(CALL(fd,(void*)-1,0,0,0)==0);
    ERR(CALL(fd,v,1,0,1),EINVAL);
    ERR(CALL(fd,v,1,99,0),EINVAL);
    ERR(CALL(-1,v,1,0,0),EBADF);
    ERR(CALL(STDOUT_FILENO,v,1,0,0),EBADF);
    ERR(CALL(fd,(void*)-1,1,0,0),EFAULT);
    ERR(DROP(1025),EINVAL);
    ERR(DROP(~0UL),EINVAL);
    v[1023]=(struct iovec){a,1};
    *a=44;
    CHECK(DROP(1024)==1 && !*a);
    *a=21; a[p]=22; a[2*p]=23;
    v[0]=(struct iovec){a,1};
    v[1]=(struct iovec){a+p,17};
    for (int m=0;m<=3;m++) CHECK(CALL(fd,v,2,m,0)==18);
    CHECK(*a==21 && a[p]==22);
    /* Later import errors precede all range effects. */
    v[2]=(struct iovec){a,~0UL};
    ERR(DROP(3),EINVAL);
    v[2]=(struct iovec){(void*)-1,1};
    ERR(DROP(3),EFAULT);
    v[2]=(struct iovec){(void*)0x7fffffffe000UL,8192};
    ERR(DROP(3),EFAULT);
    CHECK(*a==21 && a[p]==22);
    v[2]=(struct iovec){a+2*p+1,1};
    CHECK(DROP(3)==18 && !*a && !a[p] && a[2*p]==23);
    ERR(CALL(fd,v+2,1,4,0),EINVAL);
    CHECK(munmap(a+5*p,p)==0);
    v[0]=(struct iovec){a+5*p,p};
    ERR(DROP(1),ENOMEM);
    v[0]=(struct iovec){a,5};
    v[1]=(struct iovec){a+5*p,p};
    CHECK(DROP(2)==5);
    /* Discard the source table before consuming its second entry. */
    struct iovec *alias=(void*)(a+3*p);
    alias[0]=(struct iovec){alias,p};
    alias[1]=(struct iovec){a+2*p,31};
    CHECK(CALL(fd,alias,2,4,0)==p+31 && !a[2*p] && !alias[0].iov_len);
    a[4*p]=37;
    CHECK(!mprotect(a+4*p,p,PROT_READ));
    CHECK(!syscall(462,a+4*p,p,0UL));
    v[0]=(struct iovec){a+4*p,1};
    ERR(DROP(1),EPERM);
    CHECK(a[4*p]==37);
    int second=dup(fd);
    CHECK(second>=0 && !close(fd));
    ERR(DROP(1),EBADF);
    CHECK(CALL(second,v,1,0,0)==1);
    CHECK(!close(second));
    puts("vectoradvice ok");
    return 0;
}
'''


class VectorAdvice(unittest.TestCase):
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
        self.assertTrue(proc.stdout.endswith(b'vectoradvice ok\n'))
        return proc.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        native = self.native()
        binary = self.compile(True)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/vectoradvice', binary, '--', '/vectoradvice'],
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
            ('ArchFlow_vaRun', 'progress = 0\nstep:', 'progress = 1\nstep:', None, None),
            ('VaSnapshotGuard', 'count > 1024', 'count > 1025',
             'lt (lit 0x400) count', 'lt (lit 0x401) count'),
            ('VaSnapshotGuard', 'size = count << 4', 'size = count << 3',
             'shl count (lit 0x4)', 'shl count (lit 0x3)'),
            ('VaLengthsGuard', 'if n > room goto fault', 'if n > a goto fault',
             'lt (sat top a) n fault', 'lt a n fault'),
            ('VaSelfGuard', 'if t != 13 goto bad', 'if t != 12 goto bad',
             'eq kind (lit 0xd)', 'eq kind (lit 0xc)'),
            ('VaSelfGuard', 'if t == 4 goto absent', 'if t == 5 goto absent',
             'eq s (lit 0x4) absent', 'eq s (lit 0x5) absent'),
            ('VaSelfGuard', 'if pid != t goto foreign', 'if t != t goto foreign',
             'eq pid me', 'eq me me'),
            ('VaProgressGuard', 'progress = progress + n', 'progress = progress + a',
             'plus progress n', 'plus progress a'),
            ('VaProgressGuard', 'if progress == 0 goto error', 'if progress == 1 goto error',
             'eq progress z (ret rc)', 'eq progress (lit 0x1) (ret rc)'),
            ('VaSealGuard', 'if rc != 0 goto sealed', 'if rc != 1 goto sealed',
             'eq blocked z', 'eq blocked (lit 0x1)'),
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
