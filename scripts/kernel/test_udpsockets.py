"""Compare IPv4 datagram options and option copy bounds with native Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#define REQUIRE(x) do { if (!(x)) return __LINE__; } while (0)

#include <fcntl.h>
#include <poll.h>
#define ERROR(x,e) REQUIRE((x) == -1 && errno == (e))
static int option(int fd, int opt, int expected) {
    int v = -1;
    socklen_t len = sizeof v;
    return !getsockopt(fd, SOL_SOCKET, opt, &v, &len) && len == sizeof v && v == expected;
}
int main(void) {
    ERROR(socket(AF_INET, SOCK_DGRAM | 0x100, 0), EINVAL);
    ERROR(socket(AF_INET, SOCK_DGRAM, IPPROTO_TCP), EPROTONOSUPPORT);
    int s = socket(AF_INET, SOCK_DGRAM, 0);
    int c = socket(AF_INET, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, IPPROTO_UDP);
    REQUIRE(s >= 0 && c >= 0 && fcntl(c, F_GETFD) == FD_CLOEXEC);
    int flags = fcntl(c, F_GETFL);
    REQUIRE(flags >= 0 && (flags & O_NONBLOCK));
    REQUIRE(option(s, SO_DOMAIN, AF_INET) && option(c, SO_TYPE, SOCK_DGRAM));
    REQUIRE(option(s, SO_PROTOCOL, IPPROTO_UDP) && option(c, SO_ACCEPTCONN, 0));
    REQUIRE(option(c, SO_ERROR, 0));
    unsigned char bytes[2] = {0, 123};
    socklen_t len = 1;
    REQUIRE(!getsockopt(c, SOL_SOCKET, SO_PROTOCOL, bytes, &len));
    REQUIRE(len == 1 && bytes[0] == IPPROTO_UDP && bytes[1] == 123);
    ERROR(listen(s, 1), EOPNOTSUPP);
    ERROR(accept(c, NULL, NULL), EOPNOTSUPP);
    ERROR(accept4(c, NULL, NULL, SOCK_NONBLOCK), EOPNOTSUPP);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    REQUIRE(!bind(s, (struct sockaddr *)&a, sizeof a));
    len = sizeof a;
    REQUIRE(!getsockname(s, (struct sockaddr *)&a, &len) && len == sizeof a && a.sin_port);
    REQUIRE(!connect(c, (struct sockaddr *)&a, len));
    struct sockaddr_in peer;
    REQUIRE(!getpeername(c, (struct sockaddr *)&peer, &len) && len == sizeof peer);
    REQUIRE(peer.sin_family == AF_INET && peer.sin_addr.s_addr == htonl(INADDR_LOOPBACK));
    REQUIRE(peer.sin_port == a.sin_port);
    int alias = dup(c);
    REQUIRE(alias >= 0 && !close(s));
    /* A connected send to the just-released loopback port queues ECONNREFUSED. */
    REQUIRE(send(c, "x", 1, 0) == 1);
    struct pollfd p = {.fd = c, .events = POLLIN};
    REQUIRE(poll(&p, 1, 1000) == 1 && (p.revents & POLLERR));
    REQUIRE(option(c, SO_TYPE, SOCK_DGRAM));
    REQUIRE(option(alias, SO_ERROR, ECONNREFUSED) && option(c, SO_ERROR, 0));
    REQUIRE(!close(alias) && !close(c));
    puts("udp options ok");
    return 0;
}
'''


class UdpSockets(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'udpsockets'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=tmp.name, check=True, timeout=30)
        result = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(result, b'udp options ok\n')
        return binary, result

    def test_linux(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/udpsockets', binary, '--', '/udpsockets'],
                                     cwd=binary.parent, capture_output=True,
                                     stdin=subprocess.DEVNULL, timeout=45)
                self.assertEqual((run.returncode, run.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), run.stderr)

    def test_repinned(self):
        import test_machine
        harness = test_machine.FormApplications()
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        harness.cwd = Path(tmp.name)

        def mutate(module, old, new):
            path = harness.cwd / (module + '.form')
            src = path.read_text()
            self.assertEqual(src.count(old), 1)
            path.write_text(src.replace(old, new))

        for module, segment, old, new, plan, change, law in (
            ('Loop', 'loopCall_create', 'if a != 2 goto streams', 'if a != 1 goto streams',
             'eq first (lit 0x2)\n    (eq (band', 'eq first (lit 0x1)\n    (eq (band', 'UdpAdmission'),
            ('Loop', 'loopCall_create', 'if v == 2 goto udp', 'if v == 1 goto udp',
             '(lit 0x2) (udp frame ret) fallback', '(lit 0x1) (udp frame ret) fallback', 'UdpAdmission'),
            ('SockOpts', 'optionCall_datagram', 'if opt == 4 goto pending', 'if opt == 3 goto pending',
             'eq opt (lit 0x4) (pendingError', 'eq opt (lit 0x3) (pendingError', 'UdpOptionSafe'),
            ('SockOpts', 'optionCall_datagram',
             'datagram:\nvalue = 0\nif level != 1 goto unknown',
             'datagram:\nvalue = 0\nif level != 2 goto unknown',
             'eq level (lit 0x1) (eq nr', 'eq level (lit 0x2) (eq nr', 'UdpOptionSafe'),
        ):
            for paired in (False, True):
                with self.subTest(mutation=new, paired=paired):
                    baseline = harness._valid_frame(module)
                    mutate(module, old, new)
                    if paired:
                        mutate(module + 'Flow', plan, change)
                    expected = law if paired else 'ArchFlow_' + segment
                    harness._assert_repinned_rejected(baseline, expected.encode())


if __name__ == '__main__':
    unittest.main()
