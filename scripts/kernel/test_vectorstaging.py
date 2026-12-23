"""UDP disjoint vectors, aliasing and user-copy faults."""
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
#include <arpa/inet.h>
#include <sys/socket.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    int s = socket(AF_INET, SOCK_DGRAM, 0), t = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in a = {.sin_family=AF_INET, .sin_addr.s_addr=htonl(INADDR_LOOPBACK)};
    socklen_t n = sizeof a;
    if (s < 0 || bind(t,(void *)&a,n) || getsockname(t,(void *)&a,&n)) return 1;
    char payload[] = "def----abc";
    struct iovec out[] = {{payload+7,3},{(void *)1,0},{payload,3}};
    struct msghdr m = {.msg_name=(void *)1,.msg_namelen=n,.msg_iov=out,.msg_iovlen=3};
    if (sendmsg(s,&m,0)!=-1 || errno!=EFAULT) return 2;
    m.msg_name=&a;
    out[2].iov_base=(void *)1;
    if (sendmsg(s,&m,0)!=-1 || errno!=EFAULT) return 3;
    out[2].iov_base=payload;
    if (sendmsg(s,&m,0)!=6) return 4;
    char b[10]="---------";
    struct iovec in[]={{b+6,2},{(void *)1,2}};
    unsigned char from[4]={0,0,33,44};
    struct msghdr r={.msg_name=from,.msg_namelen=2,.msg_iov=in,.msg_iovlen=2};
    int peek=MSG_PEEK|MSG_DONTWAIT;
    if (recvmsg(t,&r,peek)!=-1 || errno!=EFAULT) return 5;
    in[1].iov_base=b;
    r.msg_name=(void *)1;
    if (recvmsg(t,&r,peek)!=-1 || errno!=EFAULT) return 6;
    r.msg_name=from; r.msg_namelen=2;
    memset(b,'-',9);
    if (recvmsg(t,&r,peek|MSG_TRUNC)!=6 || r.msg_flags!=MSG_TRUNC ||
        strcmp(b,"cd----ab-") || r.msg_namelen!=16 || from[0]!=AF_INET ||
        from[1] || from[2]!=33 || from[3]!=44) return 7;
    in[0]=(struct iovec){&in[1],2}; in[1]=(struct iovec){b,3};
    r.msg_name=NULL; r.msg_namelen=0;
    if (recvmsg(t,&r,MSG_DONTWAIT)!=5 || r.msg_flags!=MSG_TRUNC ||
        memcmp(&in[1],"ab",2) || memcmp(b,"cde",3)) return 8;
    r.msg_iovlen=0;
    if (recvmsg(t,&r,MSG_DONTWAIT)!=-1 || errno!=EAGAIN) return 9;
    puts("vector staging ok");
    return 0;
}
'''
class VectorStaging(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'vectorstaging'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'vector staging ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/vectorstaging', binary, '--', '/vectorstaging'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

if __name__ == '__main__':
    unittest.main()
