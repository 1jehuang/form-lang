"""Read-only NETLINK_ROUTE Linux differential and repinned guard controls."""
import re
import shutil
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
PROBE = r'''
#define _GNU_SOURCE
#include <stdio.h>
#include <errno.h>
#include <sys/socket.h>
#include <linux/rtnetlink.h>
#include <unistd.h>
#include <string.h>
#define MUST(t) do { if (!(t)) { printf("failed %d errno %d\n",__LINE__,errno); return 1; } } while (0)
#define FAIL(t,e) MUST((t)==-1 && errno==(e))
// Compare transport invariants only. Never print host addresses or link data.
int main(void) {
    struct { struct nlmsghdr h; struct ifinfomsg i; } q = {
        .h = {.nlmsg_len=sizeof(q), .nlmsg_type=RTM_GETLINK,
              .nlmsg_flags=NLM_F_REQUEST|NLM_F_DUMP, .nlmsg_seq=7}
    };
    struct sockaddr_nl kernel = {.nl_family=AF_NETLINK}, from;
    struct nlmsghdr h;
    int fd = socket(AF_NETLINK, SOCK_RAW, NETLINK_ROUTE);
    MUST(fd >= 0);
    FAIL(recv(fd,&h,sizeof h,MSG_DONTWAIT),EAGAIN);
    for (int mode=0; mode<3; ++mode) {
        struct iovec io = {&q,sizeof q};
        struct msghdr msg = {.msg_name=&kernel, .msg_namelen=sizeof kernel,
                             .msg_iov=&io, .msg_iovlen=1};
        if (!mode) MUST(sendmsg(fd,&msg,MSG_NOSIGNAL|MSG_DONTWAIT)==sizeof q);
        if (mode==1) MUST(sendto(fd,&q,sizeof q,0,NULL,0)==sizeof q);
        if (mode==2) MUST(write(fd,&q,sizeof q)==sizeof q);
        memset(&from,0xff,sizeof from);
        io=(struct iovec){0};
        char control[32];
        msg.msg_control=control; msg.msg_controllen=sizeof control;
        msg.msg_name=&from;
        int len=recvmsg(fd,&msg,MSG_TRUNC|MSG_PEEK|MSG_DONTWAIT);
        MUST(len>(int)sizeof h && msg.msg_flags==MSG_TRUNC && !msg.msg_controllen);
        MUST(msg.msg_namelen==12 && from.nl_family==AF_NETLINK && !from.nl_pid && !from.nl_groups);
        struct msghdr empty={0};
        MUST(recvmsg(fd,&empty,MSG_PEEK|MSG_TRUNC)==len && empty.msg_flags==MSG_TRUNC);
        socklen_t size=2;
        memset(&from,0xff,sizeof from);
        MUST(recvfrom(fd,&h,sizeof h,MSG_PEEK,(void *)&from,&size)==sizeof h);
        MUST(size==12 && from.nl_family==AF_NETLINK && from.nl_pid==0xffffffffu);
        MUST(h.nlmsg_type==RTM_NEWLINK && h.nlmsg_seq==q.h.nlmsg_seq);
        FAIL(recv(fd,(void *)1,1,MSG_PEEK),EFAULT);
        io=(struct iovec){&h,sizeof h};
        MUST(recvmsg(fd,&msg,MSG_TRUNC)==len && msg.msg_flags==MSG_TRUNC);
        // Host dumps can have multiple pages of links.
        for (;;) {
            int n=recv(fd,&h,sizeof h,MSG_TRUNC|MSG_PEEK|MSG_DONTWAIT);
            MUST(n>=(int)sizeof h && h.nlmsg_seq==q.h.nlmsg_seq);
            if (h.nlmsg_type==NLMSG_DONE) { MUST(n==20); break; }
            MUST(h.nlmsg_type==RTM_NEWLINK && read(fd,&h,sizeof h)==sizeof h);
        }
        union { struct nlmsghdr hdr; unsigned char bytes[32]; } done;
        if (!mode) {
            // Incoming payload overwrites the iovec itself.
            union { struct iovec iov; unsigned char bytes[32]; } alias;
            alias.iov=(struct iovec){alias.bytes,sizeof alias};
            msg.msg_iov=&alias.iov;
            MUST(recvmsg(fd,&msg,0)==20 && msg.msg_flags==0);
            memcpy(done.bytes,alias.bytes,20);
        } else if (mode==1) {
            size=sizeof from;
            MUST(recvfrom(fd,&done,sizeof done,0,(void *)&from,&size)==20);
            MUST(size==12 && !from.nl_pid && !from.nl_groups);
        } else MUST(read(fd,&done,sizeof done)==20);
        MUST(done.hdr.nlmsg_type==NLMSG_DONE && done.hdr.nlmsg_seq==q.h.nlmsg_seq);
        FAIL(recv(fd,&h,sizeof h,MSG_DONTWAIT),EAGAIN);
        ++q.h.nlmsg_seq;
    }
    MUST(close(fd)==0);
    puts("netlink transport ok");
    return 0;
}
'''


class NlData(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'nldata'
        subprocess.run(['cc','-O2','-x','c','-','-o',binary], input=PROBE.encode(), check=True)
        result = subprocess.run([binary], capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout), (0, b'netlink transport ok\n'))
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/nldata', binary, '--', '/nldata'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_proof(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'NlData.form'
        flow = self.cwd / 'NlDataFlow.form'
        code, plan = source.read_bytes(), flow.read_bytes()

        def check():
            return subprocess.run([FORM, '--proof-frame', source.name, frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('NlDelivery', b'full > 288', b'full > 289', (b'0x120', b'0x121')),
            ('NlDelivery', b'userOk size 4 1', b'userOk size 4 0',
             (b'cuserOk size (lit 0x4) (lit 0x1)', b'cuserOk size (lit 0x4) (lit 0x0)')),
            ('ArchFlow_nlReceive', b'userOk buf n 1', b'userOk buf n 0', None),
            ('ArchFlow_nlData', b'userOk hdr 56 1', b'userOk hdr 48 1', None),
            ('ArchFlow_nlData', b'ptr = load64 hdr 32', b'ptr = load64 hdr 40', None),
            ('ControlExact', b'if x != 15 goto packet', b'if x != 14 goto packet',
             (b'eq x6 (lit 0xf)', b'eq x6 (lit 0xe)')),
            ('PutExact', b'store64 tmp n', b'store64 tmp width',
             (b'write64 (plus h (lit 0x1b8)) (lit 0x0) cap',
              b'write64 (plus h (lit 0x1b8)) (lit 0x0) width')),
            ('NlAdmission', b'x = load64 h 24', b'x = load64 h 32',
             (b'read64 h (lit 0x18)', b'read64 h (lit 0x20)')),
            ('NlConsumption', b'h + 384', b'h + 383',
             (b'plus h (lit 0x180)', b'plus h (lit 0x17f)')),
            ('NlDestination', b'userOk name size 0', b'userOk name 12 0',
             (b'cuserOk name (band size (lit 0xffffffff)) (lit 0x0)', b'cuserOk name (lit 0xc) (lit 0x0)')),
            ('NlDestination', b'if size > 128 goto invalid', b'if size > 129 goto invalid',
             (b'lt (lit 0x80) (band size', b'lt (lit 0x81) (band size')),
            ('NlAdmission', b'load64 h 488\nif x != 0 goto request',
             b'load64 h 480\nif x != 0 goto request',
             (b'read64 h (lit 0x1e8) (fun (count : V) =>\n  (eq count (lit 0x0)\n  (ret',
              b'read64 h (lit 0x1e0) (fun (count : V) =>\n  (eq count (lit 0x0)\n  (ret')),
            ('NlConsumption', b'x = opts & 2\n', b'x = opts & 4\n',
             (b'band opts (lit 0x2)', b'band opts (lit 0x4)')),
        ]
        for decl, before, after, coordinated in cases:
            with self.subTest(decl=decl, anchor=before):
                self.assertEqual(code.count(before), 1)
                source.write_bytes(code.replace(before, after))
                if coordinated:
                    self.assertEqual(plan.count(coordinated[0]), 1)
                flow.write_bytes(plan.replace(*coordinated) if coordinated else plan)
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module NlData [0-9a-f]{64}$',
                                         b'module NlData ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
