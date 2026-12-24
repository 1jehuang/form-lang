"""Forked transfer of live endpoints over a separate Unix stream."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"line %d errno %d\n",__LINE__,errno); exit(1); } } while (0)
typedef int rights[3];
union control { struct cmsghdr h; char bytes[CMSG_SPACE(sizeof(rights))]; };
static void transfer(int s, rights f, int sending, int flags) {
    union control c = {0};
    char tag = sending ? 'r' : 0;
    struct iovec v = {&tag,1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=sizeof c};
    if (sending) {
        c.h.cmsg_level = SOL_SOCKET;
        c.h.cmsg_type = SCM_RIGHTS;
        c.h.cmsg_len = CMSG_LEN(sizeof(rights));
        memcpy(CMSG_DATA(&c.h),f,sizeof(rights));
        CHECK(sendmsg(s,&m,0)==1);
    } else {
        CHECK(recvmsg(s,&m,flags)==1 && tag=='r');
        CHECK(!(m.msg_flags & MSG_CTRUNC) && m.msg_controllen==sizeof c);
        CHECK(c.h.cmsg_level==SOL_SOCKET && c.h.cmsg_type==SCM_RIGHTS);
        CHECK(c.h.cmsg_len==CMSG_LEN(sizeof(rights)));
        memcpy(f,CMSG_DATA(&c.h),sizeof(rights));
        for (int i=0;i<3;i++) CHECK(fcntl(f[i],F_GETFD)==((flags & MSG_CMSG_CLOEXEC)?FD_CLOEXEC:0));
    }
}
static void drop(rights f) {
    for (int i=0;i<3;i++) CHECK(!close(f[i]));
}
static void trial(int type, char *path) {
    int s[2], gate[2], p[2], a[2], status;
    char ch;
    rights f;
    CHECK(!socketpair(AF_UNIX,SOCK_STREAM,0,s) && !pipe(gate));
    pid_t child = fork();
    CHECK(child>=0);
    if (!child) {
        CHECK(!close(s[0]) && !close(gate[1]));
        CHECK(read(gate[0],&ch,1)==1 && ch=='g' && !close(gate[0]));
        transfer(s[1],f,0,MSG_PEEK|MSG_CMSG_CLOEXEC);
        CHECK(read(f[1],&ch,1)==1 && ch=='a');
        drop(f);
        transfer(s[1],f,0,0);
        CHECK(read(f[0],&ch,1)==1 && ch=='p' && read(f[0],&ch,1)==0);
        CHECK(read(f[1],&ch,1)==1 && ch=='b');
        CHECK(read(f[2],&ch,1)==1 && ch=='?' && write(f[2],"!",1)==1);
        drop(f);
        CHECK(!close(s[1]));
        _exit(0);
    }
    // Create the rights after fork so the child has no inherited copies.
    CHECK(!close(s[1]) && !close(gate[0]));
    CHECK(!pipe(p) && write(p[1],"p",1)==1 && !close(p[1]));
    CHECK(!socketpair(AF_UNIX,type|SOCK_CLOEXEC,0,a) && write(a[0],"?",1)==1);
    f[0]=p[0]; f[1]=mkstemp(path); f[2]=a[1];
    CHECK(f[1]>=0 && !unlink(path) && write(f[1],"ab",2)==2 && lseek(f[1],0,SEEK_SET)==0);
    transfer(s[0],f,1,0);
    drop(f);
    CHECK(write(gate[1],"g",1)==1 && !close(gate[1]));
    CHECK(waitpid(child,&status,0)==child && status==0);
    CHECK(read(a[0],&ch,1)==1 && ch=='!' && read(a[0],&ch,1)==0);
    CHECK(!close(a[0]) && !close(s[0]));
}
int main(int argc, char **argv) {
    CHECK(argc==3);
    trial(SOCK_STREAM,argv[1]);
    trial(SOCK_SEQPACKET,argv[2]);
    puts("stream and seqpacket transfer ok");
}
'''


class PairTransfer(unittest.TestCase):
    def check_output_bytes(self, output):
        self.assertEqual(output, b'stream and seqpacket transfer ok\n')

    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'pairtransfer'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=tmp.name, check=True, timeout=30)
        result = subprocess.run([binary, 'stream.XXXXXX', 'packet.XXXXXX'], cwd=tmp.name,
                                capture_output=True, check=True, timeout=10)
        self.assertEqual(result.stderr, b'')
        self.check_output_bytes(result.stdout)
        with self.assertRaises(AssertionError):
            self.check_output_bytes(result.stdout[:-1] + b'!')
        return binary, result.stdout.decode('ascii')

    def test_linux(self):
        self.native()

    def test_guest(self):
        import test_machine
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[app.args.index('--kvm')] = backend
                app.elf('/pairtransfer', binary)
                output = app.launch('/pairtransfer', '/tmp/stream.XXXXXX', '/tmp/packet.XXXXXX')
                self.assertEqual(output, 'Form Kernel: x86_64\n' + native)


if __name__ == '__main__':
    unittest.main()
