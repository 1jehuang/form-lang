"""Per-send credentials on a named UNIX stream, compared with Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

PROBE = r'''
#define _GNU_SOURCE
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"failed line %d\n",__LINE__); exit(1); } } while (0)
#define CREDS CMSG_SPACE(sizeof(struct ucred))
#define RIGHTS CMSG_SPACE(sizeof(int))
union control { struct cmsghdr h; char bytes[CREDS + RIGHTS]; };
static int corrupt;

static void receive(int s, char want, pid_t pid, int flags) {
    union control c = {0};
    char tag = 0;
    struct iovec v = {&tag,1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=sizeof c};
    if (want=='t') m.msg_controllen = 0;
    CHECK(recvmsg(s,&m,flags|MSG_DONTWAIT)==1 && tag==want);
    CHECK((m.msg_flags & MSG_CTRUNC)==(want=='t' ? MSG_CTRUNC : 0));
    if (!pid || want=='t') {
        CHECK(m.msg_controllen==0);
        return;
    }
    CHECK(m.msg_controllen==CREDS+(want=='r' ? RIGHTS : 0));
    struct cmsghdr *h = CMSG_FIRSTHDR(&m);
    struct ucred u;
    CHECK(h && h->cmsg_level==SOL_SOCKET && h->cmsg_type==SCM_CREDENTIALS);
    CHECK(h->cmsg_len==CMSG_LEN(sizeof u));
    memcpy(&u,CMSG_DATA(h),sizeof u);
    if (corrupt) u.pid ^= 1;
    if (u.pid!=pid || u.uid!=getuid() || u.gid!=getgid()) {
        fputs("sender mismatch\n",stderr);
        exit(2);
    }
    h = CMSG_NXTHDR(&m,h);
    if (want=='r') {
        int fd;
        CHECK(h && h->cmsg_level==SOL_SOCKET && h->cmsg_type==SCM_RIGHTS);
        CHECK(h->cmsg_len==CMSG_LEN(sizeof fd));
        memcpy(&fd,CMSG_DATA(h),sizeof fd);
        CHECK(read(fd,&tag,1)==1 && tag=='F');
        CHECK(close(fd)==0);
        h = CMSG_NXTHDR(&m,h);
    }
    CHECK(!h);
}

static void passfile(int s, char *path) {
    int fd = mkstemp(path);
    CHECK(fd>=0 && unlink(path)==0);
    CHECK(write(fd,"F",1)==1 && lseek(fd,0,SEEK_SET)==0);
    union control c = {0};
    struct iovec v = {"r",1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=RIGHTS};
    c.h.cmsg_level = SOL_SOCKET;
    c.h.cmsg_type = SCM_RIGHTS;
    c.h.cmsg_len = CMSG_LEN(sizeof fd);
    memcpy(CMSG_DATA(&c.h),&fd,sizeof fd);
    CHECK(sendmsg(s,&m,0)==1 && close(fd)==0);
}

int main(int argc, char **argv) {
    corrupt = argc==3;
    pid_t me = getpid();
    struct sockaddr_un a = {.sun_family=AF_UNIX};
    int n = snprintf(a.sun_path+1,sizeof a.sun_path-1,"senderprobe.%d",me);
    socklen_t len = offsetof(struct sockaddr_un,sun_path)+1+n;
    int listener = socket(AF_UNIX,SOCK_STREAM,0);
    int tx = socket(AF_UNIX,SOCK_STREAM,0);
    CHECK(bind(listener,(void *)&a,len)==0 && listen(listener,1)==0);
    CHECK(connect(tx,(void *)&a,len)==0);
    int rx = accept(listener,NULL,NULL);
    int alias = dup(rx), on = 1, off = 0;
    CHECK(alias>=0 && close(listener)==0);
    CHECK(write(tx,"a",1)==1);
    receive(rx,'a',0,0);
    CHECK(setsockopt(alias,SOL_SOCKET,SO_PASSCRED,&on,sizeof on)==0);
    CHECK(write(tx,"p",1)==1);
    receive(rx,'p',me,MSG_PEEK);
    receive(alias,'p',me,0);
    CHECK(write(tx,"t",1)==1);
    receive(rx,'t',me,0);
    passfile(tx,argv[1]);
    receive(rx,'r',me,0);

    // Queue both writes before receiving. The connected peer is still the parent.
    pid_t child = fork();
    CHECK(child>=0);
    if (!child) _exit(write(tx,"c",1)==1 ? 0 : 1);
    int status;
    CHECK(waitpid(child,&status,0)==child && status==0);
    CHECK(write(tx,"b",1)==1);
    receive(rx,'c',child,0);
    receive(rx,'b',me,0);
    CHECK(setsockopt(rx,SOL_SOCKET,SO_PASSCRED,&off,sizeof off)==0);
    CHECK(write(tx,"z",1)==1);
    receive(alias,'z',0,0);
    puts("stream senders ok");
    return 0;
}
'''


class SenderProbe(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'senderprobe'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=tmp.name, check=True, timeout=30)
        cmd = [binary, 'sender.XXXXXX']
        result = subprocess.check_output(cmd, cwd=tmp.name, text=True, timeout=10)
        self.assertEqual(result, 'stream senders ok\n')
        bad = subprocess.run([*cmd, 'corrupt'], cwd=tmp.name, capture_output=True,
                             text=True, timeout=10)
        self.assertEqual((bad.returncode, bad.stdout, bad.stderr), (2, '', 'sender mismatch\n'))
        return binary, result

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
                app.elf('/senderprobe', binary)
                output = app.launch('/senderprobe', '/tmp/sender.XXXXXX')
                self.assertEqual(output, 'Form Kernel: x86_64\n' + native)


if __name__ == '__main__':
    unittest.main()
