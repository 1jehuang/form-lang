"""SCM_RIGHTS refusal, interruption and wakeup on a stream socketpair."""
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
#include <poll.h>
#include <signal.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"line %d errno %d\n",__LINE__,errno); exit(1); } } while (0)
union single { struct cmsghdr h; char bytes[CMSG_SPACE(sizeof(int))]; };
static int sendfd(int s, int fd, char tag, int flags) {
    union single c = {0};
    struct iovec v = {&tag,1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=sizeof c};
    c.h.cmsg_level = SOL_SOCKET;
    c.h.cmsg_type = SCM_RIGHTS;
    c.h.cmsg_len = CMSG_LEN(sizeof fd);
    memcpy(CMSG_DATA(&c.h), &fd, sizeof fd);
    return sendmsg(s,&m,flags);
}
static int receive(int s, char expected) {
    union single c = {0};
    char tag = 0;
    struct iovec v = {&tag,1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=sizeof c};
    CHECK(recvmsg(s,&m,MSG_DONTWAIT)==1 && tag==expected);
    CHECK(!(m.msg_flags & MSG_CTRUNC) && m.msg_controllen==sizeof c);
    CHECK(c.h.cmsg_level==SOL_SOCKET && c.h.cmsg_type==SCM_RIGHTS && c.h.cmsg_len==CMSG_LEN(sizeof(int)));
    int fd;
    memcpy(&fd,CMSG_DATA(&c.h),sizeof fd);
    CHECK(fd>=3 && fcntl(fd,F_GETFD)==0);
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
static volatile sig_atomic_t seen;
static void caught(int sig) { seen = sig; }

static void check_right(int s, int peer, char tag) {
    empty(peer);
    int fd=receive(s,tag);
    data(fd,peer,tag);
    data(peer,fd,'x');
    CHECK(!close(fd));
    eof(peer);
    CHECK(!close(peer));
}
static void drain(int s, int peer, int count) {
    check_right(s,peer,'a');
    while (count--) {
        char ch;
        CHECK(read(s,&ch,1)==1 && ch=='f');
    }
}
static void exercise(int concurrent) {
    int s[2], a[2], b[2], count=0;
    pair(s);
    pair(a);
    pair(b);
    CHECK(!fcntl(s[0],F_SETFL,0));
#ifndef FORM_GUEST
    int size=4096;
    CHECK(!setsockopt(s[0],SOL_SOCKET,SO_SNDBUF,&size,sizeof size));
#endif
    CHECK(sendfd(s[0],a[1],'a',0)==1 && !close(a[1]));
#ifndef FORM_GUEST
    // Linux has no one-batch limit. Saturate its actual send buffer instead.
    while (send(s[0],"f",1,MSG_DONTWAIT)==1) CHECK(++count<4096);
    CHECK(errno==EAGAIN);
#endif
    CHECK(sendfd(s[0],b[1],'b',MSG_DONTWAIT)==-1 && errno==EAGAIN);
    CHECK(!fcntl(s[0],F_SETFL,O_NONBLOCK));
    CHECK(sendfd(s[0],b[1],'b',0)==-1 && errno==EAGAIN);
    CHECK(!fcntl(s[0],F_SETFL,0));
    if (!concurrent) {
        struct sigaction action={.sa_handler=caught};
        struct itimerval timer={.it_value={.tv_usec=100000}};
        sigemptyset(&action.sa_mask);
        CHECK(!sigaction(SIGALRM,&action,NULL));
        CHECK(!setitimer(ITIMER_REAL,&timer,NULL));
        CHECK(sendfd(s[0],b[1],'b',0)==-1 && errno==EINTR && seen==SIGALRM);
        drain(s[1],a[0],count);
        empty(s[1]);
        CHECK(sendfd(s[0],b[1],'b',MSG_DONTWAIT)==1 && !close(b[1]));
    } else {
        int p[2], status;
        CHECK(!pipe(p));
        pid_t pid=fork();
        CHECK(pid>=0);
        if (!pid) {
            CHECK(!close(p[0]) && !close(s[1]) && !close(a[0]) && !close(b[0]));
            CHECK(write(p[1],"r",1)==1);
            CHECK(sendfd(s[0],b[1],'b',0)==1 && !close(b[1]));
            CHECK(write(p[1],"d",1)==1);
            _exit(0);
        }
        CHECK(!close(p[1]) && !close(b[1]));
        char ch;
        CHECK(read(p[0],&ch,1)==1 && ch=='r');
        struct pollfd watch={.fd=p[0],.events=POLLIN};
        CHECK(poll(&watch,1,50)==0);
        drain(s[1],a[0],count);
        CHECK(read(p[0],&ch,1)==1 && ch=='d');
        CHECK(waitpid(pid,&status,0)==pid && status==0 && !close(p[0]));
    }
    check_right(s[1],b[0],'b');
    empty(s[1]);
    CHECK(!close(s[0]));
    eof(s[1]);
    CHECK(!close(s[1]));
}
int main(void) {
    exercise(0);
    exercise(1);
    puts("rights wait ok");
}
'''


class RightsWait(unittest.TestCase):
    def scratch(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def build(self, *flags, source=PROBE):
        binary = self.scratch() / 'rightswait'
        subprocess.run(['cc', '-O2', *flags, '-x', 'c', '-', '-o', binary],
                       input=source.encode(), check=True, timeout=30)
        return binary

    def native(self):
        binary = self.build()
        output = subprocess.check_output([binary], cwd=binary.parent, timeout=15)
        self.assertEqual(output, b'rights wait ok\n')
        return output

    def test_native(self):
        self.native()

    def test_guest(self):
        native = self.native()
        binary = self.build('-DFORM_GUEST')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/rightswait', binary, '--', '/rightswait'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_native_wrong_order(self):
        first = "check_right(s,peer,'a')"
        self.assertEqual(PROBE.count(first), 1)
        source = PROBE.replace(first, "check_right(s,peer,'b')")
        binary = self.build(source=source)
        result = subprocess.run([binary], cwd=binary.parent, capture_output=True, timeout=15)
        line = source[:source.index('CHECK(recvmsg')].count('\n') + 1
        self.assertEqual(result.returncode, 1)
        self.assertTrue(result.stderr.startswith(f'line {line} errno '.encode()), result.stderr)


if __name__ == '__main__':
    unittest.main()
