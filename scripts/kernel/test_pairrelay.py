"""Two-hop SCM_RIGHTS relay through an exclusively queued socket."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"line %d errno %d\n",__LINE__,errno); exit(1); } } while (0)
union single { struct cmsghdr h; char bytes[CMSG_SPACE(sizeof(int))]; };
static int sendfd(int s, int fd) {
    union single c = {0};
    struct iovec v = {"r",1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=sizeof c};
    c.h.cmsg_level = SOL_SOCKET;
    c.h.cmsg_type = SCM_RIGHTS;
    c.h.cmsg_len = CMSG_LEN(sizeof fd);
    memcpy(CMSG_DATA(&c.h), &fd, sizeof fd);
    return sendmsg(s,&m,MSG_NOSIGNAL);
}
static int receive(int s, int flags) {
    union single c = {0};
    char tag = 0;
    struct iovec v = {&tag,1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=sizeof c};
    CHECK(recvmsg(s,&m,flags|MSG_DONTWAIT)==1 && tag=='r');
    CHECK(!(m.msg_flags & MSG_CTRUNC) && m.msg_controllen==sizeof c);
    CHECK(c.h.cmsg_level==SOL_SOCKET && c.h.cmsg_type==SCM_RIGHTS && c.h.cmsg_len==CMSG_LEN(sizeof(int)));
    int fd;
    memcpy(&fd,CMSG_DATA(&c.h),sizeof fd);
    CHECK(fd>=3 && fcntl(fd,F_GETFD)==((flags & MSG_CMSG_CLOEXEC)?FD_CLOEXEC:0));
    return fd;
}
static void pair(int s[2]) {
    CHECK(!socketpair(AF_UNIX,SOCK_STREAM|SOCK_NONBLOCK,0,s));
}
static void empty(int s) {
    char ch;
    CHECK(read(s,&ch,1)==-1 && errno==EAGAIN);
}
static void eof(int s) {
    char ch;
    CHECK(read(s,&ch,1)==0);
}
static void data(int from, int to, char tag) {
    char ch;
    CHECK(write(from,&tag,1)==1 && read(to,&ch,1)==1 && ch==tag);
}
#ifdef FORM_GUEST
static void refused(int sender, int right, int receiver) {
    CHECK(sendfd(sender,right)==-1 && errno==EOPNOTSUPP);
    empty(receiver);
}
#endif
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

enum mode { RECOVER, PLAIN, TRUNCATE, UNREAD };
static void relay(enum mode mode, const char *path) {
    int s[2], carrier[2], child[2], p[2];
    pair(s);
    pair(carrier);
    pair(child);
    CHECK(!pipe2(p,O_NONBLOCK));
    int file=open(path,O_CREAT|O_EXCL|O_RDWR,0600);
    CHECK(file>=3 && !unlink(path));
    CHECK(write(file,"ab",2)==2 && lseek(file,0,SEEK_SET)==0);
    CHECK(sendfd(s[0],carrier[1])==1);
#ifdef FORM_GUEST
    refused(carrier[0],p[1],carrier[1]);
#endif
    CHECK(!close(carrier[1]));
#ifdef FORM_GUEST
    // Reject a back edge before the carrier queue is occupied.
    CHECK(sendfd(carrier[0],s[1])==-1 && errno==EOPNOTSUPP);
#endif
    rights f={child[1],p[1],file};
    transfer(carrier[0],f,1,0);
    CHECK(!close(child[1]) && !close(p[1]) && !close(file));
#ifdef FORM_GUEST
    // A third level must not append a byte.
    CHECK(sendfd(child[0],p[0])==-1 && errno==EOPNOTSUPP);
#endif
    empty(child[0]);
    empty(p[0]);
    char ch=0;
    if (mode==RECOVER) {
        int peek=receive(s[1],MSG_PEEK|MSG_CMSG_CLOEXEC);
        transfer(peek,f,0,MSG_PEEK|MSG_CMSG_CLOEXEC);
        CHECK(read(f[2],&ch,1)==1 && ch=='a');
        drop(f);
        CHECK(!close(peek));
        int receiver=receive(s[1],0);
        empty(s[1]);
        transfer(receiver,f,0,0);
        empty(receiver);
        empty(f[0]);
        data(receiver,carrier[0],'r');
        data(child[0],f[0],'x');
        data(f[0],child[0],'y');
        data(f[1],p[0],'z');
        CHECK(read(f[2],&ch,1)==1 && ch=='b');
        eof(f[2]);
        drop(f);
        CHECK(!close(receiver));
    } else if (mode==PLAIN) {
        CHECK(read(s[1],&ch,1)==1 && ch=='r');
        empty(s[1]);
    } else if (mode==TRUNCATE) {
        struct iovec v={&ch,1};
        struct msghdr m={.msg_iov=&v,.msg_iovlen=1};
        CHECK(recvmsg(s[1],&m,MSG_DONTWAIT)==1 && ch=='r');
        CHECK((m.msg_flags & MSG_CTRUNC) && !m.msg_controllen);
        empty(s[1]);
    } else {
        CHECK(!close(s[1]));
    }
    eof(child[0]);
    eof(p[0]);
    if (mode!=UNREAD) CHECK(!close(s[1]));
    CHECK(!close(s[0]) && !close(carrier[0]) && !close(child[0]) && !close(p[0]));
}
int main(int argc, char **argv) {
    CHECK(argc==2);
    relay(PLAIN,argv[1]);
    relay(TRUNCATE,argv[1]);
    relay(UNREAD,argv[1]);
    relay(RECOVER,argv[1]);
    puts("pair relay ok");
}
'''


class PairRelay(unittest.TestCase):
    def scratch(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def build(self, *flags, source=PROBE):
        binary = self.scratch() / 'pairrelay'
        subprocess.run(['cc', '-O2', *flags, '-x', 'c', '-', '-o', binary],
                       input=source.encode(), check=True, timeout=30)
        return binary

    def native(self):
        binary = self.build()
        output = subprocess.check_output([binary, 'relay.tmp'], cwd=binary.parent, timeout=15)
        self.assertEqual(output, b'pair relay ok\n')
        return output

    def test_native(self):
        self.native()

    def test_guest(self):
        native = self.native()
        binary = self.build('-DFORM_GUEST')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/pairrelay', binary, '--', '/pairrelay', '/relay.tmp'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_native_leaked_right(self):
        for close in ('!close(child[1])', '!close(p[1])'):
            with self.subTest(close=close):
                # Retain an extra reference past the expected EOF.
                self.assertEqual(PROBE.count(close), 1)
                source = PROBE.replace(close, '1')
                binary = self.build(source=source)
                result = subprocess.run([binary, 'relay.tmp'], cwd=binary.parent, capture_output=True, timeout=15)
                line = source[:source.index('CHECK(read(s,&ch,1)==0)')].count('\n') + 1
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stderr, f'line {line} errno 11\n'.encode())


if __name__ == '__main__':
    unittest.main()
