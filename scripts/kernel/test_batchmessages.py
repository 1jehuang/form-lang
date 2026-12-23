"""Compare x86-64 batch socket calls with native Linux and reject repinned faults."""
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
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("failure %d %d\n", __LINE__, errno); return 1; } } while (0)
#define TX(fd,v,n) syscall(SYS_sendmmsg, fd, v, n, MSG_DONTWAIT | MSG_NOSIGNAL)
#define RX(fd,v,n) syscall(SYS_recvmmsg, fd, v, n, MSG_DONTWAIT | MSG_WAITFORONE, NULL)
_Static_assert(sizeof(struct mmsghdr) == 64, "x86-64 mmsghdr");
static int exercise(int a, int b) {
    struct iovec src[] = {{"a",1},{"bc",2},{"def",3}};
    char data[8] = {0};
    struct iovec dst[] = {{data,3},{data+3,3},{data+6,1}};
    struct mmsghdr out[3] = {0}, in[3] = {0};
    out[0].msg_hdr = (struct msghdr){.msg_iov=src,.msg_iovlen=2};
    out[1].msg_hdr = (struct msghdr){.msg_iov=src+2,.msg_iovlen=1};
    out[2].msg_hdr = (struct msghdr){.msg_iov=(void *)1,.msg_iovlen=1};
    for (int i=0; i<3; ++i) {
        in[i].msg_hdr = (struct msghdr){.msg_iov=dst+i,.msg_iovlen=1};
        in[i].msg_len = out[i].msg_len = 123;
    }
    CHECK(TX(-1,out,1)==-1 && errno==EBADF);
    CHECK(TX(a,NULL,0)==0 && RX(b,NULL,0)==0);
    CHECK(TX(a,(void *)1,1)==-1 && errno==EFAULT);
    CHECK(RX(b,(void *)1,1)==-1 && errno==EFAULT);
    CHECK(RX(b,in,3)==-1 && errno==EAGAIN);
    CHECK(TX(a,out,3)==2);
    CHECK(out[0].msg_len==3 && out[1].msg_len==3 && out[2].msg_len==123);
    CHECK(RX(b,in,3)==2);
    CHECK(in[0].msg_len==3 && in[1].msg_len==3 && in[2].msg_len==123);
    CHECK(!strcmp(data,"abcdef"));
    CHECK(RX(b,in,1)==-1 && errno==EAGAIN);
    CHECK(shutdown(a,SHUT_WR)==0);
    CHECK(TX(a,out,1)==-1 && errno==EPIPE);
    CHECK(!close(a) && !close(b));
    puts(data);
    return 0;
}
int main(void) {
    int p[2];
    CHECK(!socketpair(AF_UNIX,SOCK_STREAM|SOCK_NONBLOCK,0,p));
    CHECK(!exercise(p[0],p[1]));
    CHECK(!socketpair(AF_UNIX,SOCK_SEQPACKET|SOCK_NONBLOCK,0,p));
    CHECK(!exercise(p[0],p[1]));
    int s=socket(AF_UNIX,SOCK_STREAM,0), a=socket(AF_UNIX,SOCK_STREAM,0);
    struct sockaddr_un addr = {.sun_family=AF_UNIX};
    socklen_t n=3+snprintf(addr.sun_path+1,32,"batch-%d",getpid());
    CHECK(s>=0 && a>=0 && !bind(s,(void *)&addr,n));
    CHECK(!listen(s,1) && !connect(a,(void *)&addr,n));
    int b=accept(s,NULL,NULL);
    CHECK(b>=0 && !exercise(a,b));
    return close(s);
}
'''

class BatchMessages(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'batchmessages'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'abcdef\n' * 3)
        return binary, native, tmp

    def test_linux_abi(self):
        binary, native, tmp = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/batchmessages', binary, '--', '/batchmessages'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        changes = [
            ('ArchFlow_multiInit', 'flags & 0xfffeffff', 'flags & 0xfffebfff'),
            ('ArchFlow_multiCall', 'multiInit frame rc', 'multiInit frame frame'),
            ('ArchFlow_multiCall_next', 'localCall frame', 'localCall rc'),
            ('MultiWritable', 'userOk ptr 60 1', 'userOk ptr 56 1',
             'userOk ptr (lit 0x3c)', 'userOk ptr (lit 0x38)'),
            ('MultiLimit', 'if count > 1024', 'if count > 1025',
             'lt cap (low count) unsupported', 'lt (lit 0x401) (low count) unsupported'),
            ('MultiPrefix', 'store32 ptr rc 56', 'store32 ptr rc 52',
             'write32 ptr (lit 0x38)', 'write32 ptr (lit 0x34)'),
            ('MultiPrefix', 'if n >= limit', 'if n >= ptr', 'lt next limit', 'lt next ptr'),
            ('MultiPrefix', 'if n == 0 goto first', 'if n == 1 goto first',
             'eq n z (ret rc)', 'eq n (lit 0x1) (ret rc)'),
            ('MultiDelegate', 'if rc == 4096 goto next', 'if rc == 0 goto next',
             'eq n more (again frame)', 'eq n (lit 0x0) (again frame)'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'MultiMsg', 'MultiMsgFlow', 'MultiMsgLaw',
                         'MessageFlow', 'MessageLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'MultiMsg.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for declaration, old, new, *paired in changes:
                with self.subTest(declaration=declaration, source=old):
                    profile.write_text(pinned)
                    code = (HERE / 'MultiMsg.form').read_text()
                    self.assertEqual(code.count(old), 1)
                    (root / 'MultiMsg.form').write_text(code.replace(old, new))
                    plan = (HERE / 'MultiMsgFlow.form').read_text()
                    if paired:
                        self.assertEqual(plan.count(paired[0]), 1)
                        plan = plan.replace(*paired)
                    (root / 'MultiMsgFlow.form').write_text(plan)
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
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {declaration} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
