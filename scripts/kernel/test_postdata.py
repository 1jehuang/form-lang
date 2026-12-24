"""Scalar AF_UNIX Linux differential and repinned guard controls."""
import re
import shutil
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
PROBE = r'''
#define _GNU_SOURCE
#include <stdio.h>
#include <errno.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#include <string.h>
#define MUST(t) do { if (!(t)) { printf("failed %d errno %d\n",__LINE__,errno); return 1; } } while (0)
#define FAIL(t,e) MUST((t)==-1 && errno==(e))
int main(void) {
    int a=socket(AF_UNIX,SOCK_DGRAM|SOCK_NONBLOCK,0);
    int b=socket(AF_UNIX,SOCK_DGRAM|SOCK_NONBLOCK,0);
    struct sockaddr_un x={.sun_family=AF_UNIX}, y, from;
    socklen_t len=3+sprintf(x.sun_path+1,"post.%d.x",getpid()), n;
    y=x; y.sun_path[len-3]='y';
    struct sockaddr *ax=(void *)&x, *by=(void *)&y, *src=(void *)&from;
    char buf[16]={0};
    MUST(a>=0 && b>=0 && bind(b,by,len)==0);
    FAIL(recvfrom(b,buf,1,0,NULL,NULL),EAGAIN);
    MUST(sendto(a,"A",1,0,by,len)==1);
    n=sizeof from;
    MUST(recvfrom(b,buf,1,0,src,&n)==1 && !n && buf[0]=='A');
    MUST(bind(a,ax,len)==0 && connect(a,by,len)==0);
    MUST(write(a,"packet",6)==6);
    memset(&from,0xaa,sizeof from); n=3;
    MUST(recvfrom(b,buf,2,MSG_PEEK|MSG_TRUNC,src,&n)==6);
    MUST(n==len && !memcmp(&from,&x,3) && ((unsigned char *)&from)[3]==0xaa);
    MUST(!memcmp(buf,"pa",2) && !buf[2]);
    n=sizeof from;
    MUST(recvfrom(b,buf,4,0,src,&n)==4 && n==len && !memcmp(&from,&x,len));
    MUST(!memcmp(buf,"pack",4));
    MUST(sendto(a,NULL,0,0,NULL,0)==0);
    MUST(recvfrom(b,NULL,0,0,NULL,NULL)==0);
    FAIL(sendto(a,(void *)1,3,0,NULL,0),EFAULT);
    MUST(write(a,"B",1)==1);
    FAIL(recvfrom(b,buf,1,MSG_PEEK,src,NULL),EFAULT);
    FAIL(recvfrom(b,(void *)1,1,MSG_PEEK,NULL,NULL),EFAULT);
    MUST(read(b,buf,1)==1 && buf[0]=='B');
    MUST(write(a,"C",1)==1);
    n=0xffffffff;
    FAIL(recvfrom(b,buf,1,0,src,&n),EINVAL);
    FAIL(read(b,buf,1),EAGAIN);
    FAIL(shutdown(a,3),EINVAL);
    MUST(shutdown(a,SHUT_WR)==0);
    FAIL(sendto(a,"x",1,MSG_NOSIGNAL,NULL,0),EPIPE);
    puts("scalar datagrams ok");
    return 0;
}
'''


class PostData(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'postdata'
        subprocess.run(['cc','-O2','-x','c','-','-o',binary], input=PROBE.encode(), check=True)
        result = subprocess.run([binary], capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout), (0, b'scalar datagrams ok\n'))
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/postdata', binary, '--', '/postdata'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_proof(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'PostData.form'
        flow = self.cwd / 'PostDataFlow.form'
        code, plan = source.read_bytes(), flow.read_bytes()

        def check():
            return subprocess.run([FORM, '--proof-frame', source.name, frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('ArchFlow_postReceive', b'slot + 144', b'slot + 143', None),
            ('ArchFlow_postSource', b'size 4 1', b'size 4 0', None),
            ('PostAdmission', b'userOk buf n 0', b'userOk buf n 1',
             (b'cuserOk buf n (lit 0x0)', b'cuserOk buf n (lit 0x1)')),
            ('PostSelector', b'0xffffbfbf', b'0xffffbfbe', (b'0xffffbfbf', b'0xffffbfbe')),
        ]
        for decl, before, after, coordinated in cases:
            with self.subTest(decl=decl):
                self.assertEqual(code.count(before), 1)
                source.write_bytes(code.replace(before, after))
                if coordinated:
                    self.assertEqual(plan.count(coordinated[0]), 1)
                flow.write_bytes(plan.replace(*coordinated) if coordinated else plan)
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module PostData [0-9a-f]{64}$',
                                         b'module PostData ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
