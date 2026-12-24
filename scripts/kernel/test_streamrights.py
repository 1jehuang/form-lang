"""Live stream rights, including ownership across peek and unread close."""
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
int main(void) {
    int s[2], p[2];
    char ch;
    CHECK(!socketpair(AF_UNIX,SOCK_STREAM,0,s));
    CHECK(sendfd(s[0],-1)==-1 && errno==EBADF);
#ifdef FORM_GUEST
    CHECK(sendfd(s[0],s[1])==-1 && errno==EOPNOTSUPP);
    for (int i=0;i<2;i++) {
        CHECK(sendfd(s[0],i)==1);
        int copy=receive(s[1],0);
        CHECK(fcntl(copy,F_GETFL)==fcntl(i,F_GETFL) && !close(copy));
    }
#endif
    CHECK(!pipe2(p,O_NONBLOCK));
    CHECK(sendfd(s[0],p[0])==1 && !close(p[0]));
    int peek=receive(s[1],MSG_PEEK|MSG_CMSG_CLOEXEC);
    CHECK(write(p[1],"ab",2)==2 && read(peek,&ch,1)==1 && ch=='a');
    CHECK(!close(peek));
    int reader=receive(s[1],0);
    CHECK(read(reader,&ch,1)==1 && ch=='b');
    CHECK(sendfd(s[0],p[1])==1 && !close(p[1]));
    int writer=receive(s[1],0);
    CHECK(write(writer,"c",1)==1 && read(reader,&ch,1)==1 && ch=='c');
    CHECK(sendfd(s[0],writer)==1 && !close(writer));
    CHECK(read(reader,&ch,1)==-1 && errno==EAGAIN);
    CHECK(!close(s[1]));
    CHECK(read(reader,&ch,1)==0);
    CHECK(!close(reader) && !close(s[0]));
    puts("pipe rights ok");
}
'''


class StreamRights(unittest.TestCase):
    def scratch(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def build(self, *flags):
        binary = self.scratch() / 'streamrights'
        subprocess.run(['cc', '-O2', *flags, '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def native(self):
        binary = self.build()
        output = subprocess.check_output([binary], cwd=binary.parent, timeout=15)
        self.assertEqual(output, b'pipe rights ok\n')
        return output

    def test_native(self):
        self.native()

    def test_guest(self):
        native = self.native()
        binary = self.build('-DFORM_GUEST')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/streamrights', binary, '--', '/streamrights'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        root = self.scratch()
        for name in ('Architecture', 'Words', 'Frame', 'MultiMsg', 'MultiMsgFlow',
                     'MultiMsgLaw', 'MessageFlow', 'MessageLaw'):
            shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
        profile = root / 'Architecture.form'
        pinned = profile.read_text()
        frame = root / 'proof'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'MultiMsg.form', frame],
                                  cwd=root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        original = frame.read_bytes()
        self.assertTrue(original)
        for law, old, new, before, after in (
            ('MessageShare', 'if kind == 1 goto share', 'if kind == 9 goto share',
             'eq kind (lit MsgW1) (ret d)', 'eq kind (lit 0x9) (ret d)'),
            ('MessageShare', 'if d == 0 goto file', 'if d == 1 goto file',
             'eq d (lit MsgW0)\n      (msgFile', 'eq d (lit MsgW1)\n      (msgFile'),
            ('MessageRelease', 'if refs != 0 goto release', 'if refs != 1 goto release',
             'eq (sat refs7 (lit MsgW1)) (lit MsgW0)', 'eq (sat refs7 (lit MsgW1)) (lit MsgW1)'),
            ('MessageRelease', 'if refs != 6 goto release', 'if refs != 2 goto release',
             'eq kind (lit MsgW6)\n', 'eq kind (lit MsgW2)\n'),
            ('MessageShare', 'call loanAllow d box', 'call loanAllow d d',
             'loanAllow d box (fun', 'loanAllow d d (fun'),
            ('MessageShare', 'if kind == 9 goto pair', 'if kind == 8 goto pair',
             'eq kind (lit 0x9)', 'eq kind (lit 0x8)'),
            ('MessageRelease', 'call loanDrop d refs', 'call loanDrop d n',
             'loanDrop d6 (sat refs7 (lit MsgW1))', 'loanDrop d6 n'),
            ('MessageQueue', 'call loanTake d', 'call loanTake box',
             'loanTake d4 box (fun', 'loanTake box box (fun'),
            ('MessageQueue', 'store64 box n\nreturn 0', 'store64 box i\nreturn 0',
             'write64 box (lit 0x0) n\n', 'write64 box (lit 0x0) i\n'),
            ('MessageStage', 'call msgShare num box', 'call msgShare num control',
             'msgShare num25 box', 'msgShare num25 control'),
            ('MessageGuard', 'call loanCarrier p', 'call loanCarrier q',
             'loanCarrier box2 (fun', 'loanCarrier q1 (fun'),
            ('MessageGuard', 'if size != 0 goto blocked', 'if size != 1 goto blocked',
             'eq size5 (lit MsgW0) go', 'eq size5 (lit MsgW1) go'),
            ('MessageQueue', 'call loanTake d box', 'call loanTake d d',
             'loanTake d4 box (fun', 'loanTake d4 d4 (fun'),
            ('MessageGuard', 'if p != 0 goto parse', 'if p != 1 goto parse',
             'eq ready (lit MsgW0)', 'eq ready (lit MsgW1)'),
            ('MessageRelease', 'if child != 0 goto descend', 'if child != 1 goto descend',
             'eq child z', 'eq child one'),
            ('MessageRelease', 'if parent != 0 goto release', 'if parent != 1 goto release',
             'eq parent z\n', 'eq parent one\n'),
            ('MessageRelease', 'if parent == 0 goto done', 'if parent == 1 goto done',
             'eq parent z (ret z)', 'eq parent one (ret z)'),
            ('MessageRelease', 'left = n', 'left = box',
             'jumprelease child m box (sat n one)', 'jumprelease child m box box'),
            ('MessageRelease', 'n = left', 'n = parent',
             'jumprelease parent left z left', 'jumprelease parent parent z left'),
            ('MessageRelease', 'call eventForget d', 'call eventForget box',
             'eventForget d6', 'eventForget box'),
        ):
            with self.subTest(law=law, mutation=new):
                for filename, a, b in [('MultiMsg.form', old, new), ('MessageFlow.form', before, after)]:
                    source = (HERE / filename).read_text()
                    self.assertEqual(source.count(a), 1)
                    (root / filename).write_text(source.replace(a, b))
                profile.write_text(pinned)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr.decode())
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(r'(?m)^module MultiMsg [0-9a-f]{64}$',
                                         'module MultiMsg ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr.decode(), f'declaration {law} failed type checking\n')
                self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
