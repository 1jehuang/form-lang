"""Loopback UDP comparison and implementation-linked guard regressions."""
import shutil
import re
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from mutation_plan import plan_name

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / "form"
KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) {fprintf(stderr,"line %d errno %d\n", __LINE__, errno); return 1;} } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
#define SA(x) ((struct sockaddr *)&(x))
int main(void) {
    int tx = socket(AF_INET, SOCK_DGRAM|SOCK_NONBLOCK, 0);
    int rx = socket(AF_INET, SOCK_DGRAM|SOCK_NONBLOCK, 0);
    struct sockaddr_in dst = {.sin_family=AF_INET,.sin_addr.s_addr=htonl(INADDR_LOOPBACK)};
    struct sockaddr_in src, local;
    socklen_t n = sizeof(dst);
    CHECK(tx >= 0 && rx >= 0 && bind(rx, SA(dst), n) == 0);
    CHECK(getsockname(rx, SA(dst), &n) == 0 && dst.sin_port);
    struct iovec in[] = {{"ab",2},{NULL,0},{"WXYZ",4}};
    struct msghdr msg = {.msg_name=&dst,.msg_namelen=n,.msg_iov=in,.msg_iovlen=3};
    CHECK(sendmsg(tx,&msg,MSG_NOSIGNAL) == 6);
    CHECK(getsockname(tx, SA(local), &n) == 0 && local.sin_port);
    char bytes[16];
    memset(bytes,'!',sizeof bytes);
    memset(&src,0xff,sizeof src);
    struct iovec out[] = {{bytes+8,1},{bytes,3}};
    struct msghdr answer = {.msg_name=&src,.msg_namelen=sizeof src,.msg_iov=out,.msg_iovlen=2};
    CHECK(recvmsg(rx,&answer,MSG_PEEK|MSG_TRUNC) == 6);
    CHECK(answer.msg_flags == MSG_TRUNC && answer.msg_namelen == 16);
    CHECK(src.sin_family == AF_INET && src.sin_port == local.sin_port);
    CHECK(src.sin_addr.s_addr == dst.sin_addr.s_addr && !memcmp(src.sin_zero,(char[8]){0},8));
    CHECK(bytes[8]=='a' && bytes[9]=='!' && !memcmp(bytes,"bWX!",4));
    out[1].iov_len=5;
    CHECK(recvmsg(rx,&answer,0)==6 && !answer.msg_flags && !memcmp(bytes,"bWXYZ!",6));
    ERR(recvmsg(rx,&answer,MSG_DONTWAIT),EAGAIN);
    CHECK(connect(tx,SA(dst),sizeof dst)==0);
    msg.msg_name=NULL; msg.msg_namelen=0; msg.msg_iovlen=0;
    CHECK(sendmsg(tx,&msg,0)==0);
    msg.msg_iovlen=3;
    CHECK(sendmsg(tx,&msg,0)==6);
    CHECK(recvmsg(rx,&answer,0)==0);
    CHECK(recvmsg(rx,&answer,0)==6 && !memcmp(bytes,"bWXYZ",5));
    ERR(recvmsg(rx,&answer,0),EAGAIN);
    puts("udp staged exchange");
    return 0;
}
'''


class UDPBridge(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'udpbridge'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'udp staged exchange\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/udpbridge', binary, '--', '/udpbridge'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_packets(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'UDP', 'UDPFlow', 'UDPLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'UDP.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, old, new in (
                ('UDPStageSendGuard', 'total > 4080', 'total > 4081', 'lt (lit 0xff0) total', 'lt (lit 0xff1) total'),
                ('UDPStageTargetGuard', 'v != 0x100007f', 'v != 0x200007f', 'eq v6 (lit 0x100007f)', 'eq v6 (lit 0x200007f)'),
                ('UDPStageRecvGuard', 'rc = flags & 0xffffbf9d', 'rc = flags & 0xffffbf9f', 'band flags (lit 0xffffbf9d)', 'band flags (lit 0xffffbf9f)'),
                ('UDPStageTakeGuard', 'payload > 4080', 'payload > 4081', 'lt (lit 0xff0) payload8', 'lt (lit 0xff1) payload8'),
                ('UDPStageTakeGuard', 'v = flags & 2', 'v = flags & 4', 'band flags (lit 0x2)', 'band flags (lit 0x4)'),
                ('ArchFlow_udpStageDeliver', 'udpPush dst v data total', 'udpPush dst v data port', '', ''),
            ):
                with self.subTest(declaration=declaration, mutation=after):
                    profile.write_bytes(pinned)
                    prefix, source = (HERE / 'UDP.form').read_text().split('proc udpStageTarget')
                    self.assertEqual(source.count(before), 1)
                    (root / 'UDP.form').write_text(prefix + 'proc udpStageTarget' + source.replace(before, after))
                    start = 'def ' + plan_name(pinned.decode(), 'udpStageTarget') + ' '
                    base, plan = (HERE / 'UDPFlow.form').read_text().split(start)
                    if old:
                        self.assertEqual(plan.count(old), 2 if after == 'v = flags & 4' else 1)
                        plan = plan.replace(old, new)
                    (root / 'UDPFlow.form').write_text(base + start + plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module UDP [0-9a-f]{64}$',
                                             b'module UDP ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
