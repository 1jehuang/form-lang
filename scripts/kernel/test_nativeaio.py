"""Raw Linux AIO comparisons, bounded guest cases and coordinated proof controls."""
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
#include <linux/aio_abi.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#define EXPECT(x,v) do { errno=0; long r=(x); if(r==-1) r=-errno; if(r!=(v)) {printf("line %d: %ld expected %ld\n",__LINE__,r,(long)(v)); return 1;} } while(0)
#define CHECK(x) EXPECT(!!(x),1)
#define SET(c) syscall(206,16L,&(c))
#define DEL(c) syscall(207,c)
#define GET(c,m,n,e) syscall(208,c,(long)(m),(long)(n),e,&zero)
#define PUT(n,v) syscall(209,c,(long)(n),v)
int main(void) {
    aio_context_t c=0,d=0;
    struct timespec zero={0};
    struct io_event e[16];
    int fd=open("aio.tmp",O_RDWR|O_CREAT|O_EXCL,0600);
    CHECK(fd>=0);
    EXPECT(unlink("aio.tmp"),0);
    char data[]="abc",buf[4]={0};
    struct iocb w={.aio_fildes=fd,.aio_lio_opcode=IOCB_CMD_PWRITE,.aio_buf=(unsigned long)data,.aio_nbytes=3,.aio_offset=2,.aio_data=42};
    struct iocb rcb=w;
    rcb.aio_buf=(unsigned long)buf;
    rcb.aio_lio_opcode=IOCB_CMD_PREAD;
    rcb.aio_data=43;
    struct iocb *v[]={&w,&rcb,NULL};
    EXPECT(syscall(206,0L,&c),-EINVAL);
    EXPECT(SET(c),0);
    CHECK(c!=0);
    EXPECT(SET(c),-EINVAL);
    EXPECT(SET(d),0);
    EXPECT(GET(c,1,0,e),-EINVAL);
    EXPECT(GET(c,1,1,e),0);
    EXPECT(PUT(-1,v),-EINVAL);
    EXPECT(PUT(1,NULL),-EFAULT);
    EXPECT(PUT(1,v+2),-EFAULT);
    w.aio_fildes=-1;
    EXPECT(PUT(1,v),-EBADF);
    w.aio_fildes=fd;
    w.aio_offset=-1; EXPECT(PUT(1,v),-EINVAL); w.aio_offset=2;
    w.aio_buf=1; EXPECT(PUT(1,v),1); EXPECT(GET(c,0,1,e),1); EXPECT(e[0].res,-EFAULT); w.aio_buf=(unsigned long)data;
    EXPECT(PUT(3,v),2);
    EXPECT(GET(d,0,1,e),0);
    EXPECT(syscall(210,c,&w,e),-EINVAL);
    EXPECT(GET(c,1,1,e),1);
    CHECK(e[0].obj==(unsigned long)&w && e[0].data==42 && e[0].res==3 && !e[0].res2);
    EXPECT(syscall(333,c,0L,1L,e,&zero,NULL),1);
    CHECK(e[0].obj==(unsigned long)&rcb && e[0].data==43 && e[0].res==3 && !e[0].res2);
    CHECK(!strcmp(buf,"abc"));
    EXPECT(lseek(fd,0,SEEK_CUR),0);
    EXPECT(GET(c,0,1,e),0);
    for (int i=0;i<32;i++) {
        w.aio_data=i;
        EXPECT(PUT(1,v),1);
        if(i>=15){ EXPECT(GET(c,0,1,e),1); EXPECT(e[0].data,i-15); }
    }
    EXPECT(GET(c,0,15,e),15);
    for(int i=0;i<15;i++) EXPECT(e[i].data,i+17);
    pid_t child=fork();
    CHECK(child>=0);
    if(!child) _exit(GET(c,0,1,e)==-1 && errno==EINVAL ? 0 : 1);
    int status=-1;
    EXPECT(waitpid(child,&status,0),child);
    EXPECT(status,0);
#ifdef GUEST
    EXPECT(syscall(208,c,1L,1L,e,NULL),-EOPNOTSUPP);
    EXPECT(syscall(333,c,0L,1L,e,&zero,&zero),-EOPNOTSUPP);
    w.aio_lio_opcode=IOCB_CMD_FSYNC;
    EXPECT(PUT(1,v),-EOPNOTSUPP);
    w.aio_lio_opcode=IOCB_CMD_PWRITE;
    for(int i=0;i<16;i++) EXPECT(PUT(1,v),1);
    EXPECT(PUT(1,v),-EAGAIN);
    EXPECT(GET(c,0,1,NULL),-EFAULT);
    EXPECT(GET(c,0,15,e),15);
#endif
    EXPECT(DEL(c),0);
    EXPECT(DEL(c),-EINVAL);
    EXPECT(DEL(d),0);
    EXPECT(close(fd),0);
    puts("aio ok");
    return 0;
}
'''


class NativeAio(unittest.TestCase):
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
        self.assertTrue(proc.stdout.endswith(b'aio ok\n'))
        return proc.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        native = self.native()
        binary = self.compile(True)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/aio', binary, '--', '/aio'],
                                        cwd=self.root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Frame', 'Words', 'AioLaw', 'Architecture', 'AioFlow', 'Aio'):
            shutil.copyfile(HERE / (name + '.form'), self.root / (name + '.form'))
        profile = self.root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Aio.form', frame],
                                  cwd=self.root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, before, after, plan, altered in (
            ('ArchFlow_aioTransfer_ok', 'store64 event t 16', 'store64 event t 8', None, None),
            ('AioResident', 'if t == 2 goto ok', 'if t == 3 goto ok', 'eq (band t10 (lit 0x3)) (lit 0x2)', 'eq (band t10 (lit 0x3)) (lit 0x3)'),
            ('AioOwner', 'v == token', 'v == pid', 'eq v9 token', 'eq v9 pid'),
            ('AioPublish', 'used >= 16', 'used >= 17', 'lt used2 (lit 0x10)', 'lt used2 (lit 0x11)'),
            ('AioPublish', 'userOk cb 64 1', 'userOk cb 64 0', 'userOk cb (lit 0x40) (lit 0x1)', 'userOk cb (lit 0x40) (lit 0x0)'),
            ('AioPublish', 'op > 1', 'op > 2', 'lt (lit 0x1) op14', 'lt (lit 0x2) op14'),
            ('AioPublish', 't = t & 15', 't = t & 31', 'band (plus t16 used2) (lit 0xf)', 'band (plus t16 used2) (lit 0x1f)'),
            ('AioPublish', 't != 0 goto failed' + chr(10) + 'used', 't != 1 goto failed' + chr(10) + 'used', 'eq t22 (lit 0x0)', 'eq t22 (lit 0x1)'),
            ('AioConsume', 'used = used - n', 'used = used + n', 'sat used n', 'plus used n'),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                src = (HERE / 'Aio.form').read_text()
                flow = (HERE / 'AioFlow.form').read_text()
                self.assertEqual(src.count(before), 1)
                if plan:
                    self.assertEqual(flow.count(plan), 1)
                    flow = flow.replace(plan, altered)
                (self.root / 'Aio.form').write_text(src.replace(before, after))
                (self.root / 'AioFlow.form').write_text(flow)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Aio [0-9a-f]{64}$',
                                         b'module Aio ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                expected = f'declaration {declaration} failed type checking\n'.encode()
                self.assertEqual(rejected.stderr, expected)
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
