"""Loopback UDP comparison and implementation-linked guard regressions."""
import shutil
import re
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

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
static int ready(int fd) {
    struct pollfd p = {fd, POLLIN|POLLOUT, 0};
    return poll(&p, 1, 0) == 1 ? p.revents : -1;
}
int main(void) {
    int a = socket(AF_INET, SOCK_DGRAM|SOCK_NONBLOCK|SOCK_CLOEXEC, 0);
    int b = socket(AF_INET, SOCK_DGRAM|SOCK_NONBLOCK, IPPROTO_UDP);
    CHECK(a >= 0 && b >= 0 && ready(a) == POLLOUT);
    CHECK(fcntl(a, F_GETFD) & FD_CLOEXEC);
    CHECK(fcntl(a, F_GETFL) & O_NONBLOCK);
    struct sockaddr_in dst = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    struct sockaddr_in src = {0}, peer = {0};
    socklen_t z = sizeof dst;
    char buf[16] = {0};
    ERR(getpeername(a, SA(peer), &z), ENOTCONN);
    ERR(bind(b, SA(dst), 2), EINVAL);
    ERR(bind(b, (void *)1, z), EFAULT);
    CHECK(bind(b, SA(dst), z) == 0);
    CHECK(getsockname(b, SA(dst), &z) == 0 && z == 16 && dst.sin_port && dst.sin_addr.s_addr == htonl(INADDR_LOOPBACK));
    ERR(bind(a, SA(dst), z), EADDRINUSE);
    ERR(send(a,"?",1,0), EDESTADDRREQ);
    CHECK(getsockname(a, SA(src), &z) == 0 && src.sin_port && src.sin_addr.s_addr == 0);
    ERR(sendto(a,"?",1,0,SA(dst),2), EINVAL);
    ERR(recv(b,buf,1,MSG_DONTWAIT), EAGAIN);
    CHECK(sendto(a,"hello",5,MSG_NOSIGNAL,SA(dst),z) == 5);
    CHECK(sendto(a,"ABC",3,0,SA(dst),z) == 3);
    CHECK(ready(b) == (POLLIN|POLLOUT));
    CHECK(getsockname(a, SA(src), &z) == 0 && src.sin_port && src.sin_addr.s_addr == 0);
    CHECK(recvfrom(b,buf,2,MSG_PEEK|MSG_TRUNC,SA(peer),&z) == 5);
    CHECK(!memcmp(buf,"he",2) && buf[2] == 0 && peer.sin_port == src.sin_port && peer.sin_addr.s_addr == dst.sin_addr.s_addr);
    printf("peek %.2s %u\n",buf,z);
    z = 3;
    memset(&peer,0xcc,sizeof peer);
    CHECK(recvfrom(b,buf,1,0,SA(peer),&z) == 1 && z == 16 && !memcmp(&peer,&src,3) && ((unsigned char *)&peer)[3] == 0xcc);
    CHECK(read(b,buf,sizeof buf) == 3 && !memcmp(buf,"ABC",3));
    printf("read %.3s %d\n",buf,ready(b));
    CHECK(connect(a,SA(dst),z) == 0);
    CHECK(getpeername(a,SA(peer),&z) == 0 && !memcmp(&peer,&dst,16));
    CHECK(getsockname(a,SA(src),&z) == 0 && src.sin_addr.s_addr == dst.sin_addr.s_addr);
    CHECK(connect(b,SA(src),z) == 0);
    int other = socket(AF_INET, SOCK_DGRAM, 0);
    CHECK(sendto(other,"x",1,0,SA(dst),z) == 1);
    ERR(read(b,buf,1), EAGAIN);
    CHECK(write(a,"",0) == 0 && ready(b) == (POLLIN|POLLOUT));
    CHECK(recv(b,buf,1,0) == 0 && ready(b) == POLLOUT);
    for (int i=0; i<3; ++i) {
        for (char c='a'; c<='d'; ++c) CHECK(write(b,&c,1) == 1);
        for (char c='a'; c<='d'; ++c) CHECK(read(a,buf,1) == 1 && buf[0] == c);
    }
    int alias = dup(b);
    CHECK(alias >= 0 && close(b) == 0 && write(a,"xyz",3) == 3);
    CHECK(recv(alias,buf,0,MSG_TRUNC) == 3);
    ERR(recv(alias,buf,1,0), EAGAIN);
    CHECK(close(alias) == 0 && close(a) == 0 && close(other) == 0);
    for (int i=0; i<40; ++i) {
        int fd = socket(AF_INET,SOCK_DGRAM,0);
        CHECK(fd >= 0 && close(fd) == 0);
    }
    puts("connected fifo dup release");
}
'''


class Datagrams(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'datagrams'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'peek he 16\nread ABC 4\nconnected fifo dup release\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/datagrams', binary, '--', '/datagrams'],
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
                ('ArchFlow_udpRecv_copy', 'kCopy buf rc n', 'kCopy buf rc len', '', ''),
                ('ArchFlow_udpClose', 'store64 desc 0 8', 'store64 desc 0 16', '', ''),
                ('ArchFlow_udpPush_allocated', 'x = x & 3', 'x = x & 7', '', ''),
                ('UDPAdmission', 'depth >= 4', 'depth >= 5', 'lt depth (lit 0x4)', 'lt depth (lit 0x5)'),
                ('UDPAdmission', 'peer != source', 'peer != peer', 'eq peer source', 'eq peer peer'),
                ('UDPSendGuard', 'n > 4080', 'n > 4081', 'lt (lit 0xff0) n', 'lt (lit 0xff1) n'),
                ('UDPLoopback', 'rc != 0x0100007f', 'rc != 0x0200007f',
                 'eq rc8 (lit 0x100007f)', 'eq rc8 (lit 0x200007f)'),
            ):
                with self.subTest(declaration=declaration, mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'UDP.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'UDP.form').write_text(source.replace(before, after))
                    plan = (HERE / 'UDPFlow.form').read_text()
                    if old:
                        self.assertEqual(plan.count(old), 1)
                        plan = plan.replace(old, new)
                    (root / 'UDPFlow.form').write_text(plan)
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
