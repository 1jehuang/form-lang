"""Socketpair loans: queue ownership, cycle refusal and release."""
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
union control { struct cmsghdr h; char bytes[CMSG_SPACE(sizeof(int))]; };
static int sendfd(int s, int fd) {
    union control c = {0};
    struct iovec v = {"r",1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=sizeof c};
    c.h.cmsg_level = SOL_SOCKET;
    c.h.cmsg_type = SCM_RIGHTS;
    c.h.cmsg_len = CMSG_LEN(sizeof fd);
    memcpy(CMSG_DATA(&c.h), &fd, sizeof fd);
    return sendmsg(s,&m,MSG_NOSIGNAL);
}
static int receive(int s, int flags) {
    union control c = {0};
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
static void loans(void) {
    int a[2], b[2], p[2], pipefd[2];
    pair(a);
    pair(b);
    pair(p);
    CHECK(!pipe2(pipefd,O_NONBLOCK));
    int alias=dup(p[1]);
    CHECK(alias>=3);
#ifdef FORM_GUEST
    refused(p[0],alias,p[1]);
#endif
    CHECK(sendfd(a[0],p[1])==1);
#ifdef FORM_GUEST
    // The offered endpoint has rights queued, even though b is unrelated.
    refused(b[0],a[1],b[1]);
    refused(p[0],pipefd[0],alias);
#endif
    CHECK(sendfd(b[0],alias)==1 && !close(p[1]));
    int peek=receive(a[1],MSG_PEEK);
    data(p[0],peek,'x');
    data(alias,p[0],'y');
    CHECK(!close(peek));
#ifdef FORM_GUEST
    refused(p[0],pipefd[0],alias);
#endif
    int first=receive(b[1],0);
    empty(b[1]);
#ifdef FORM_GUEST
    // Draining b must not cancel a's hold, even after peek and close.
    refused(p[0],pipefd[0],first);
#endif
    int last=receive(a[1],0);
    empty(a[1]);
    CHECK(sendfd(p[0],pipefd[0])==1 && !close(pipefd[0]));
    int reader=receive(last,0);
    data(pipefd[1],reader,'z');
    CHECK(!close(reader) && !close(pipefd[1]));
    CHECK(!close(alias) && !close(first));
    data(last,p[0],'v');
    data(p[0],last,'w');
    empty(p[0]);
    CHECK(!close(last));
    eof(p[0]);
    CHECK(!close(p[0]) && !close(a[0]) && !close(a[1]) && !close(b[0]) && !close(b[1]));
}
enum discard_mode { PLAIN, TRUNCATE, UNREAD };
static void discard(enum discard_mode mode) {
    int s[2], p[2];
    pair(s);
    pair(p);
    CHECK(sendfd(s[0],p[1])==1 && !close(p[1]));
    empty(p[0]);
    char ch=0;
    if (mode==UNREAD) {
        CHECK(!close(s[1]));
    } else {
        if (mode==PLAIN) {
            CHECK(read(s[1],&ch,1)==1);
        } else {
            struct iovec v={&ch,1};
            struct msghdr m={.msg_iov=&v,.msg_iovlen=1};
            CHECK(recvmsg(s[1],&m,MSG_DONTWAIT)==1);
            CHECK((m.msg_flags & MSG_CTRUNC) && !m.msg_controllen);
        }
        CHECK(ch=='r');
        empty(s[1]);
        eof(p[0]);
        CHECK(!close(s[1]));
    }
    eof(p[0]);
    CHECK(!close(s[0]) && !close(p[0]));
}
int main(void) {
    loans();
    discard(PLAIN);
    discard(TRUNCATE);
    discard(UNREAD);
    puts("socket loans ok");
}
'''


class LoanCycle(unittest.TestCase):
    def scratch(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def build(self, *flags, source=PROBE):
        binary = self.scratch() / 'loancycle'
        subprocess.run(['cc', '-O2', *flags, '-x', 'c', '-', '-o', binary],
                       input=source.encode(), check=True, timeout=30)
        return binary

    def native(self):
        binary = self.build()
        output = subprocess.check_output([binary], cwd=binary.parent, timeout=15)
        self.assertEqual(output, b'socket loans ok\n')
        return output

    def test_native(self):
        self.native()

    def test_guest(self):
        native = self.native()
        binary = self.build('-DFORM_GUEST')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/loancycle', binary, '--', '/loancycle'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_native_leaked_right(self):
        for close in ('!close(last)', '!close(alias)'):
            with self.subTest(close=close):
                # Retain an extra reference past the expected EOF.
                self.assertEqual(PROBE.count(close), 1)
                source = PROBE.replace(close, '1')
                binary = self.build(source=source)
                result = subprocess.run([binary], cwd=binary.parent, capture_output=True, timeout=15)
                line = source[:source.index('CHECK(read(s,&ch,1)==0)')].count('\n') + 1
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stderr, f'line {line} errno 11\n'.encode())


if __name__ == '__main__':
    unittest.main()
