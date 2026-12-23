"""Raw Linux io_uring comparisons, bounded guest cases and coordinated proof controls."""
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
#include <linux/io_uring.h>
#include <stdio.h>
#include <stdint.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#define CHECK(x) do { if (!(x)) {printf("line %d errno %d%c",__LINE__,errno,10); return 1;} } while(0)
#define ENTER(n,m,f) syscall(SYS_io_uring_enter,fd,n,m,f,NULL,8)
#define WORD(off) (*(volatile unsigned *)(base+(off)))
int main(void) {
    struct io_uring_params p={0};
    int fd=syscall(SYS_io_uring_setup,4,&p);
    CHECK(fd>=0 && p.sq_entries==4 && p.cq_entries==8 && (p.features&IORING_FEAT_SINGLE_MMAP));
    char *base=mmap(NULL,4096,3,MAP_SHARED,fd,IORING_OFF_SQ_RING);
    struct io_uring_sqe *s=mmap(NULL,4096,3,MAP_SHARED,fd,IORING_OFF_SQES);
    CHECK(base!=MAP_FAILED && s!=MAP_FAILED);
    volatile struct io_uring_cqe *c=(void*)(base+p.cq_off.cqes);
    volatile unsigned *array=(void*)(base+p.sq_off.array);
    CHECK(ENTER(0,0,0x80000000u)==-1 && errno==EINVAL);
    for(unsigned k=0;k<48;k+=3){
        for(unsigned j=0;j<3;j++){
            unsigned idx=(k+j+2)&3;
            s[idx].opcode=IORING_OP_NOP;
            s[idx].user_data=0xabcdef0100000000ULL+k+j;
            array[(k+j)&3]=idx;
        }
        __atomic_store_n(&WORD(p.sq_off.tail),k+3,__ATOMIC_RELEASE);
        CHECK(ENTER(1,1,1)==1 && WORD(p.sq_off.head)==k+1);
        CHECK(ENTER(2,3,1)==2 && WORD(p.sq_off.head)==k+3);
        CHECK(__atomic_load_n(&WORD(p.cq_off.tail),__ATOMIC_ACQUIRE)==k+3);
        for(unsigned j=0;j<3;j++){
            unsigned slot=(k+j)&7;
            CHECK(c[slot].user_data==0xabcdef0100000000ULL+k+j && !c[slot].res && !c[slot].flags);
        }
        __atomic_store_n(&WORD(p.cq_off.head),k+3,__ATOMIC_RELEASE);
    }
#ifdef GUEST
    CHECK(ENTER(0,1,1)==-1 && errno==EOPNOTSUPP);
    WORD(p.cq_off.head)=49;
    CHECK(ENTER(0,1,1)==-1 && errno==EINVAL);
    WORD(p.cq_off.head)=48;
    WORD(p.sq_off.head)=WORD(p.sq_off.ring_mask)=WORD(p.cq_off.ring_mask)=~0u;
    WORD(p.cq_off.tail)=~0u;
    array[0]=~0u;
    WORD(p.sq_off.tail)=49;
    CHECK(ENTER(1,0,0)==0 && WORD(p.sq_off.dropped)==1 && WORD(p.sq_off.head)==49);
    for(unsigned j=0;j<4;j++) array[j]=j;
    WORD(p.sq_off.tail)=~0u;
    CHECK(ENTER(~0u,0,0)==4 && WORD(p.cq_off.tail)==52);
    CHECK(ENTER(4,0,0)==4 && WORD(p.cq_off.tail)==56);
    CHECK(ENTER(1,0,0)==-1 && errno==EBUSY && WORD(p.sq_off.head)==57);
#endif
    CHECK(!close(fd));
    puts("ringengine ok");
}
'''


class RingEngine(unittest.TestCase):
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
        self.assertTrue(proc.stdout.endswith(b'ringengine ok\n'))
        return proc.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        native = self.native()
        binary = self.compile(True)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ringengine', binary, '--', '/ringengine'],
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
            ('RingBudget', 'done >= pending', 'done >= want', 'lt done pending', 'lt done want'),
            ('RingBudget', 'used >= cap', 'used >= n', 'lt used cap', 'lt used n'),
            ('RingBudget', 't >= n goto drop', 't >= cap goto drop', 'lt idx n', 'lt idx cap'),
            ('RingBudget', 'store32 t result 392', 'store32 t result 388', 'lit 0x188', 'lit 0x184'),
            ('RingBudget', 'done = done + 1', 'done = done + 2', 'plus done one', 'plus done (lit 0x2)'),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                src = (HERE / 'Ring.form').read_text()
                flow = (HERE / 'RingEngineFlow.form').read_text()
                self.assertEqual(src.count(before), 1)
                if plan:
                    self.assertEqual(flow.count(plan), 1)
                    flow = flow.replace(plan, altered)
                (self.root / 'Ring.form').write_text(src.replace(before, after))
                (self.root / 'RingEngineFlow.form').write_text(flow)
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
