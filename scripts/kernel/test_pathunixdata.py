"""UNIX socketpair ABI, control ownership, and matched bad-plan regressions."""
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
#include <string.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failure %d %d\n", __LINE__, errno); return 1; } } while (0)
static int file(void) { return syscall(SYS_memfd_create, "rights", 1); }
#include <poll.h>
int main(void) {
    int pair[2], kind;
    socklen_t len = sizeof kind;
    CHECK(socketpair(AF_UNIX, SOCK_DGRAM | 0x100000, 0, pair)==-1 && errno==EINVAL);
    CHECK(socketpair(AF_UNIX, SOCK_DGRAM|SOCK_CLOEXEC|SOCK_NONBLOCK, 0, pair)==0);
    int a=pair[0], b=pair[1];
    CHECK(getsockopt(a,SOL_SOCKET,SO_TYPE,&kind,&len)==0 && kind==SOCK_DGRAM);
    CHECK((fcntl(a,F_GETFD)&FD_CLOEXEC) && (fcntl(b,F_GETFL)&O_NONBLOCK));
    struct pollfd pollb = {b,POLLIN|POLLOUT|POLLRDHUP,0};
    char data[4]={0};
    CHECK(recv(b,data,1,0)==-1 && errno==EAGAIN);
    CHECK(send(a,NULL,0,0)==0);
    CHECK(poll(&pollb,1,0)==1 && pollb.revents==(POLLIN|POLLOUT));
    CHECK(recv(b,data,1,MSG_PEEK)==0 && recv(b,NULL,0,0)==0);
    CHECK(poll(&pollb,1,0)==1 && pollb.revents==POLLOUT);
    CHECK(send(a,"abcdef",6,0)==6 && send(a,"XY",2,0)==2);
    CHECK(recv(b,data,2,MSG_PEEK|MSG_TRUNC)==6 && !memcmp(data,"ab",2));
    struct iovec v={data,1};
    struct msghdr msg={.msg_iov=&v,.msg_iovlen=1};
    CHECK(recvmsg(b,&msg,0)==1 && msg.msg_flags==MSG_TRUNC && data[0]=='a');
    CHECK(recv(b,data,4,0)==2 && !memcmp(data,"XY",2));
    CHECK(send(a,"abc",3,0)==3 && recv(b,NULL,0,MSG_TRUNC)==3);
    union { struct cmsghdr h; char raw[CMSG_SPACE(sizeof(int))]; } c={0};
    struct msghdr rights={.msg_control=&c,.msg_controllen=sizeof c};
    c.h.cmsg_level=SOL_SOCKET;
    c.h.cmsg_type=SCM_RIGHTS;
    c.h.cmsg_len=CMSG_LEN(sizeof(int));
    int fd=file();
    CHECK(fd>=0 && write(fd,"K",1)==1 && lseek(fd,0,SEEK_SET)==0);
    memcpy(CMSG_DATA(&c.h),&fd,sizeof fd);
    CHECK(sendmsg(a,&rights,0)==0 && close(fd)==0);
    memset(&c,0,sizeof c);
    CHECK(recvmsg(b,&rights,MSG_CMSG_CLOEXEC)==0 && c.h.cmsg_type==SCM_RIGHTS);
    memcpy(&fd,CMSG_DATA(&c.h),sizeof fd);
    CHECK(fcntl(fd,F_GETFD)==FD_CLOEXEC && read(fd,data,1)==1 && data[0]=='K');
    CHECK(close(fd)==0 && recv(b,data,1,0)==-1 && errno==EAGAIN);
    CHECK(shutdown(a,SHUT_WR)==0 && send(a,"x",1,MSG_NOSIGNAL)==-1 && errno==EPIPE);
    CHECK(poll(&pollb,1,0)==1 && pollb.revents==POLLOUT);
    CHECK(send(b,"x",1,0)==1 && recv(a,data,1,0)==1);
    CHECK(shutdown(a,SHUT_RD)==0 && recv(a,data,1,0)==-1 && errno==EAGAIN);
    CHECK(send(b,"x",1,MSG_NOSIGNAL)==-1 && errno==EPIPE);
    CHECK(close(a)==0 && send(b,"x",1,0)==-1 && errno==ECONNREFUSED);
    CHECK(send(b,"x",1,0)==-1 && errno==ENOTCONN);
    CHECK(close(b)==0);
    puts("dgram ok");
    return 0;
}
'''


class PathUnixData(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'pathunixdata'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'dgram ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/pathunixdata', binary, '--', '/pathunixdata'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        # A paired change bypasses plain plan equality but not the independent law.
        changes = [
            ('PairAdmission', 'if style == 2 goto supported', 'if style == 3 goto supported',
             'eq style (lit 0x2) reserve', 'eq style (lit 0x3) reserve'),
            ('PairAdmission', 'flags = style & 0x80800', 'flags = style & 0x800',
             'let flags := band rawStyle (lit 0x80800);', 'let flags := band rawStyle (lit 0x800);'),
            ('PairSendGuard', 'if bit != 2 goto sizeCheck', 'if bit != 3 goto sizeCheck',
             'eq kind (lit 0x2)\n      (read64 q', 'eq kind (lit 0x3)\n      (read64 q'),
            ('PairSendGuard', 'bit = load64 q 24\nbit = bit & 1', 'bit = load64 q 24\nbit = bit & 2',
             'band peer (lit 0x1)', 'band peer (lit 0x2)'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Local', 'ChannelFlow', 'LocalFlow', 'MessageFlow',
                         'MessageLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Local.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for declaration, old, new, *paired in changes:
                with self.subTest(declaration=declaration, source=old):
                    profile.write_text(pinned)
                    code = (HERE / 'Local.form').read_text()
                    self.assertEqual(code.count(old), 1)
                    (root / 'Local.form').write_text(code.replace(old, new))
                    plan = (HERE / 'ChannelFlow.form').read_text()
                    prefix, laws = plan.split('# Admission contract')
                    if paired:
                        self.assertEqual(prefix.count(paired[0]), 1)
                        plan = prefix.replace(*paired) + '# Admission contract' + laws
                    (root / 'ChannelFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr.decode())
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(r'(?m)^module Local [0-9a-f]{64}$',
                                             'module Local ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {declaration} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
