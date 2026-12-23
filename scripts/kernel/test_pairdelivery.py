"""Packet pair SCM_CREDENTIALS and SCM_RIGHTS vs Linux."""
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
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr,"failure line %d errno %d\n",__LINE__,errno); return 1; } } while (0)
union control { struct cmsghdr h; unsigned char bytes[64]; };
static int receive(int s, int pid, int cap, int peek, int rights) {
    union control c;
    memset(&c,0xa5,sizeof c);
    char ch;
    struct iovec v = {&ch,1};
    struct msghdr m = {.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=cap};
    CHECK(recvmsg(s,&m,peek|MSG_CMSG_CLOEXEC|MSG_DONTWAIT)==1 && ch=='x');
    int installed = rights && cap>=52;
    int trunc = cap<28 || (rights && !installed);
    CHECK(m.msg_flags==(MSG_CMSG_CLOEXEC | (trunc?MSG_CTRUNC:0)));
    int used = cap<16 ? 0 : cap<32 ? cap : !installed ? 32 : cap<56 ? cap : 56;
    CHECK(m.msg_controllen==used);
    int len = cap<16 ? 0 : cap<28 ? cap : 28;
    if (len) {
        CHECK(c.h.cmsg_level==SOL_SOCKET && c.h.cmsg_type==SCM_CREDENTIALS && c.h.cmsg_len==len);
        struct ucred expect = {pid,pid?getuid():65534,pid?getgid():65534};
        CHECK(!memcmp(CMSG_DATA(&c.h),&expect,len-16));
    }
    for (int i=len;i<(installed?32:64);i++) CHECK(c.bytes[i]==0xa5);
    if (installed) {
        struct cmsghdr *h=CMSG_NXTHDR(&m,&c.h);
        CHECK(h && h->cmsg_level==SOL_SOCKET && h->cmsg_type==SCM_RIGHTS && h->cmsg_len==20);
        int fd;
        memcpy(&fd,CMSG_DATA(h),4);
        CHECK(fcntl(fd,F_GETFD)==FD_CLOEXEC && pread(fd,&ch,1,0)==1 && ch=='F');
        CHECK(close(fd)==0);
        for (int i=52;i<64;i++) CHECK(c.bytes[i]==0xa5);
    }
    return 0;
}
static int exercise(int style) {
    int s[2], yes=1;
    CHECK(socketpair(AF_UNIX,style,0,s)==0);
    CHECK(write(s[0],"x",1)==1);
    CHECK(setsockopt(s[1],SOL_SOCKET,SO_PASSCRED,&yes,4)==0);
    CHECK(!receive(s[1],0,64,0,0));
    CHECK(write(s[0],"x",1)==1);
    for (int cap=15;cap<=32;cap++) CHECK(!receive(s[1],getpid(),cap,MSG_PEEK,0));
    CHECK(!receive(s[1],getpid(),28,0,0));
    int pid=fork();
    CHECK(pid>=0);
    if (!pid) {
        int file=open("pair-fd",O_RDWR|O_CREAT|O_TRUNC,0600);
        if (file<0 || write(file,"F",1)!=1) _exit(2);
        struct iovec v={"x",1};
        union control c={0};
        c.h.cmsg_len=20; c.h.cmsg_level=SOL_SOCKET; c.h.cmsg_type=SCM_RIGHTS;
        memcpy(CMSG_DATA(&c.h),&file,4);
        struct msghdr m={.msg_iov=&v,.msg_iovlen=1,.msg_control=&c,.msg_controllen=24};
        _exit(sendmsg(s[0],&m,0)==1 ? 0 : 3);
    }
    int status;
    CHECK(waitpid(pid,&status,0)==pid && status==0);
    int caps[]={0,15,16,19,27,28,31,32,48,51,52,55,56};
    for (int i=0;i<sizeof caps/sizeof *caps;i++) CHECK(!receive(s[1],pid,caps[i],MSG_PEEK,1));
    CHECK(!receive(s[1],pid,64,0,1));
    CHECK(close(s[0])==0 && close(s[1])==0);
    return 0;
}
int main(void) {
    CHECK(!exercise(SOCK_DGRAM));
    CHECK(!exercise(SOCK_SEQPACKET));
    puts("pairdelivery ok");
    return 0;
}
'''
class PairDelivery(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'pairdelivery'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'pairdelivery ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/pairdelivery', binary, '--', '/pairdelivery'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        # Mutation and matching CPS change leave only the independent law.
        changes = [
            ('PairStampChecked', 'a = a | t', 'a = a & t', 'bor tx rx', 'band tx rx'),
            ('PairStampChecked', 'store32 b a 65544', 'store32 b a 65540',
             '(plus b head) (lit 0x10008)', '(plus b head) (lit 0x10004)'),
            ('PairPrefixChecked', 't = opts & 2', 't = opts & 4',
             'eq (band opts (lit 0x2)) z', 'eq (band opts (lit 0x4)) z'),
            ('PairPrefixChecked', 'uid = 65534', 'uid = 65533', 'clip (lit 0xfffe)', 'clip (lit 0xfffd)'),
            ('PairDeliverChecked', 'if size < 16 goto rights', 'if size < 15 goto rights',
             'lt size (lit 0x10) (report', 'lt size (lit 0xf) (report'),
            ('PairDeliverChecked', 'if size <= 32 goto rights', 'if size <= 31 goto rights',
             'lt (lit 0x20) size (report', 'lt (lit 0x1f) size (report'),
            ('PairDeliverChecked', 'if size >= 28 goto done', 'if size >= 27 goto done',
             'lt size (lit 0x1c) (read32', 'lt size (lit 0x1b) (read32'),
            ('PairDeliverChecked', 't = t + used', 't = t + size', 'plus n used', 'plus n size'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'PostMsg', 'PostMsgFlow', 'PostMsgLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'PostMsg.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for declaration, old, new, before, after in changes:
                with self.subTest(declaration=declaration, source=old):
                    profile.write_text(pinned)
                    code = (HERE / 'PostMsg.form').read_text()
                    self.assertEqual(code.count(old), 1)
                    (root / 'PostMsg.form').write_text(code.replace(old, new))
                    plan = (HERE / 'PostMsgFlow.form').read_text()
                    self.assertEqual(plan.count(before), 1)
                    (root / 'PostMsgFlow.form').write_text(plan.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr.decode())
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(r'(?m)^module PostMsg [0-9a-f]{64}$',
                                             'module PostMsg ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {declaration} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
