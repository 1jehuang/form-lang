"""Synchronous scalar ring ABI comparisons and coordinated proof controls."""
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
#include <fcntl.h>
#include <linux/io_uring.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#define REQUIRE(x) do { if (!(x)) {printf("line %d errno %d\n",__LINE__,errno);return 1;} } while (0)
static struct io_uring_params p;
static char *ring;
static struct io_uring_sqe *sq;
static int fd;
#define WORD(o) (*(volatile unsigned *)(ring+(o)))
static int submit(int op,int file,void *buf,unsigned n,uint64_t off) {
    unsigned t=WORD(p.sq_off.tail), h=WORD(p.cq_off.head);
    unsigned i=t & p.sq_entries-1;
    sq[i]=(struct io_uring_sqe){.opcode=op,.fd=file,.addr=(uintptr_t)buf,
        .len=n,.off=off,.user_data=0x100000000ULL+t};
    WORD(p.sq_off.array+4*i)=i;
    __atomic_store_n(&WORD(p.sq_off.tail),t+1,__ATOMIC_RELEASE);
    if(syscall(426,fd,1,1,1,NULL,0)!=1 ||
       __atomic_load_n(&WORD(p.cq_off.tail),__ATOMIC_ACQUIRE)!=h+1)return -999;
    struct io_uring_cqe c=((struct io_uring_cqe *)(ring+p.cq_off.cqes))[h & (p.cq_entries-1)];
    __atomic_store_n(&WORD(p.cq_off.head),h+1,__ATOMIC_RELEASE);
    return c.user_data==0x100000000ULL+t && !c.flags ? c.res : -998;
}
int main(void) {
    fd=syscall(425,4,&p);
    REQUIRE(fd>=0 && (p.features & 9)==9);
    static union { struct io_uring_probe probe; char bytes[16+256*8]; } u;
    REQUIRE(syscall(427,fd,8,&u,257)==-1 && errno==EINVAL);
    REQUIRE(syscall(427,fd,8,(void*)1,24)==-1 && errno==EFAULT);
    u.bytes[207]=1;
    REQUIRE(syscall(427,fd,8,&u,24)==-1 && errno==EINVAL);
    u.bytes[207]=0;
    REQUIRE(!syscall(427,fd,8,&u,24) && u.probe.ops_len==24);
    for(int i=0;i<24;i++) {
        int supported=i==0||i==3||i==22||i==23;
        REQUIRE(u.probe.ops[i].op==i);
        if(supported) REQUIRE(u.probe.ops[i].flags==1);
#ifdef GUEST
        else REQUIRE(!u.probe.ops[i].flags);
#endif
    }
    ring=mmap(NULL,4096,3,MAP_SHARED,fd,0);
    sq=mmap(NULL,4096,3,MAP_SHARED,fd,IORING_OFF_SQES);
    REQUIRE(ring!=MAP_FAILED && sq!=MAP_FAILED);
    int f=open("ring-data",O_CREAT|O_RDWR|O_TRUNC,0600);
    REQUIRE(f>=0);
    char b[4]={0};
    REQUIRE(submit(0,-1,NULL,0,0)==0);
    REQUIRE(submit(23,f,"abc",3,0)==3);
    REQUIRE(submit(3,f,NULL,0,0)==0);
    REQUIRE(submit(22,f,b,2,1)==2 && !memcmp(b,"bc",2));
    REQUIRE(lseek(f,0,SEEK_CUR)==0);
    REQUIRE(submit(22,f,b,2,-1)==2 && !memcmp(b,"ab",2));
    REQUIRE(lseek(f,0,SEEK_CUR)==2);
    REQUIRE(submit(22,-1,b,1,0)==-EBADF);
    REQUIRE(submit(22,f,(void*)1,1,0)==-EFAULT);
    REQUIRE(submit(23,f,(void*)1,1,0)==-EFAULT);
    int ro=open("ring-data",O_RDONLY);
    REQUIRE(ro>=0 && submit(23,ro,b,1,0)==-EBADF);
#ifdef GUEST
    REQUIRE(submit(255,-1,NULL,0,0)==-EINVAL);
#endif
    puts("ringio ok");
    return 0;
}
'''


class RingIO(unittest.TestCase):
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
        proc = subprocess.run([self.compile()], cwd=self.root, capture_output=True, timeout=30)
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertTrue(proc.stdout.endswith(b'ringio ok\n'))
        return proc.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        native = self.native()
        binary = self.compile(True)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ringio', binary, '--', '/ringio'],
                                        cwd=self.root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Frame', 'Words', 'Architecture', 'Ring', 'RingDispatch', 'RingGuard',
                     'RingStateFlow', 'RingStateLaw', 'RingIOFlow', 'RingIOLaw',
                     'RingEngineFlow', 'RingEngineLaw'):
            shutil.copyfile(HERE / (name + '.form'), self.root / (name + '.form'))
        profile = self.root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Ring.form', frame],
                                  cwd=self.root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, before, after, plan, altered in (
            ('ArchFlow_ringOp_file', 'fdTransfer d buf n op pos', 'fdTransfer d buf n op n', None, None),
            ('RingAccess', 'call volumeSync\nreturn t', 'call volumeSync\nreturn 0',
             '(ret t48)', '(ret (lit 0x0))'),
            ('RingAccess', 'flush:\nif pos != 0', 'flush:\nif pos != 1',
             'eq pos (lit 0x0)', 'eq pos (lit 0x1)'),
            ('RingDecode', 'load32 sqe 28\nif t != 0', 'load32 sqe 28\nif t != 1',
             'eq t4 (lit 0x0)', 'eq t4 (lit 0x1)'),
            ('RingDecode', 'op > 255', 'op > 256', 'lt (lit 0xff) op2', 'lt (lit 0x100) op2'),
            ('RingAccess', 't == 2 goto transfer', 't == 3 goto transfer', 'band t29 (lit 0x3)) (lit 0x2)', 'band t29 (lit 0x3)) (lit 0x3)'),
            ('RingProbe', 'n > 256', 'n > 257', 'lt (lit 0x100)', 'lt (lit 0x101)'),
            ('RingZero', 'i >= size', 'i >= n', 'lt i size', 'lt i n'),
            ('RingHeader', 'n <= 24', 'n <= 25', 'lt (lit 0x18) n', 'lt (lit 0x19) n'),
            ('RingSupport', 'i == 22', 'i == 21', 'eq i (lit 0x16)', 'eq i (lit 0x15)'),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                src = (HERE / 'Ring.form').read_text()
                flow = (HERE / 'RingIOFlow.form').read_text()
                self.assertEqual(src.count(before), 1)
                if plan:
                    self.assertEqual(flow.count(plan), 1)
                    flow = flow.replace(plan, altered)
                (self.root / 'Ring.form').write_text(src.replace(before, after))
                (self.root / 'RingIOFlow.form').write_text(flow)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Ring [0-9a-f]{64}$',
                                         b'module Ring ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                expected = f'declaration {declaration} failed type checking\n'.encode()
                self.assertEqual(rejected.stderr, expected)
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
