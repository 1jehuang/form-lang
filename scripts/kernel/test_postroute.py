"""Compare AF_UNIX datagram routing and option bounds with native Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <stddef.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { perror(#x); return __LINE__; } } while (0)
static int option(int fd, int opt, int expected) {
    for (int i = 0; i <= 6; i++) {
        unsigned char bytes[8], wanted[8];
        memset(bytes, 0xa5, sizeof bytes);
        memset(wanted, 0xa5, sizeof wanted);
        int count = i > 4 ? 4 : i;
        memcpy(wanted + 1, &expected, count);
        socklen_t n = i;
        CHECK(!getsockopt(fd, SOL_SOCKET, opt, bytes + 1, &n));
        CHECK(n == count && !memcmp(bytes, wanted, sizeof bytes));
    }
    return 0;
}
int main(void) {
    int a = socket(AF_UNIX, SOCK_DGRAM, 0), b = socket(AF_UNIX, SOCK_DGRAM, 0);
    int d = dup(b), value = -7;
    CHECK(a >= 0 && b >= 0 && d >= 0);
    CHECK(!option(b, SO_TYPE, SOCK_DGRAM));
    CHECK(!option(b, SO_DOMAIN, AF_UNIX));
    CHECK(!option(b, SO_PROTOCOL, 0));
    CHECK(!option(b, SO_ERROR, 0));
    CHECK(!option(b, SO_ACCEPTCONN, 0));
    CHECK(!option(b, SO_PASSCRED, 0));
    CHECK(!setsockopt(d, SOL_SOCKET, SO_PASSCRED, &value, sizeof value));
    CHECK(!option(b, SO_PASSCRED, 1) && !option(a, SO_PASSCRED, 0));
    value = 0;
    CHECK(setsockopt(b, SOL_SOCKET, SO_PASSCRED, &value, 3) == -1 && errno == EINVAL);
    CHECK(setsockopt(b, SOL_SOCKET, SO_PASSCRED, (void *)1, 4) == -1 && errno == EFAULT);
    CHECK(!option(d, SO_PASSCRED, 1));
    CHECK(!setsockopt(b, SOL_SOCKET, SO_PASSCRED, &value, 4));
    CHECK(!option(d, SO_PASSCRED, 0));
    socklen_t len = 4;
    CHECK(getsockopt(b, SOL_SOCKET, SO_PASSCRED, (void *)1, &len) == -1 && errno == EFAULT);
    CHECK(getsockopt(b, SOL_SOCKET, SO_PASSCRED, &value, (void *)1) == -1 && errno == EFAULT);
    CHECK(getsockopt(b, SOL_SOCKET, 9999, &value, &len) == -1 && errno == ENOPROTOOPT);
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    len = offsetof(struct sockaddr_un, sun_path) + 1 +
        snprintf(addr.sun_path + 1, sizeof addr.sun_path - 1, "postroute-%d", getpid());
    CHECK(!bind(b, (void *)&addr, len));
    char buf[4] = {0};
    CHECK(sendto(a, "one", 3, 0, (void *)&addr, len) == 3);
    struct iovec vec = {buf, 3};
    struct msghdr msg = {.msg_iov = &vec, .msg_iovlen = 1};
    CHECK(recvmsg(d, &msg, MSG_DONTWAIT) == 3 && !memcmp(buf, "one", 3));
    msg.msg_name = &addr;
    msg.msg_namelen = len;
    memcpy(buf, "two", 3);
    CHECK(sendmsg(a, &msg, 0) == 3);
    memset(buf, 0, sizeof buf);
    CHECK(recvfrom(b, buf, 3, MSG_DONTWAIT, NULL, NULL) == 3 && !memcmp(buf, "two", 3));
    CHECK(!connect(a, (void *)&addr, len));
    CHECK(!shutdown(a, SHUT_WR));
    CHECK(send(a, "x", 1, MSG_NOSIGNAL) == -1 && errno == EPIPE);
    CHECK(!close(d) && !close(b) && !close(a));
    puts("post routes ok");
    return 0;
}
'''


class PostRoute(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'postroute'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=tmp.name, check=True, timeout=30)
        result = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(result, b'post routes ok\n')
        return binary, result

    def test_linux(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/postroute', binary, '--', '/postroute'],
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

        for module, law, old, new, plan, change in (
            ('Local', b'PostForward', 'postMessages frame desc', 'postMessages frame frame',
             'vector frame desc (fun', 'vector frame frame (fun'),
            ('Local', b'PostForward', 'if kind == 24 goto post', 'if kind == 23 goto post',
             'eq kind (lit 0x18) (eq nr', 'eq kind (lit 0x17) (eq nr'),
            ('SockOpts', b'PostPass', 'cell = sock + 64', 'cell = sock + 72',
             'let cell := plus sock (lit 0x40);\n  let save', 'let cell := plus sock (lit 0x48);\n  let save'),
            ('SockOpts', b'PostPass', 'if opt == 16 goto passcred', 'if opt == 15 goto passcred',
             'eq opt (lit 0x10) pass (eq nr', 'eq opt (lit 0xf) pass (eq nr'),
            ('SockOpts', b'PostPass', 'ok = call userOk buf 4 0', 'ok = call userOk buf 4 1',
             'userOk buf four z (fun', 'userOk buf four one (fun'),
            ('SockOpts', b'PostPass', 'value = 1\nsave:', 'value = 2\nsave:',
             'read32 buf z (fun (v : V) => eq v z (save v) (save one)', 'read32 buf z (fun (v : V) => eq v z (save v) (save (lit 0x2))'),
            ('SockOpts', b'PostPass', 'if n < 4 goto invalid', 'if n < 3 goto invalid',
             'lt n four (refuse (lit 0x16))\n    (userOk', 'lt n (lit 0x3) (refuse (lit 0x16))\n    (userOk'),
        ):
            with self.subTest(mutation=new):
                baseline = harness._valid_frame(module)
                mutate(module, old, new)
                mutate(module + 'Flow', plan, change)
                # The setter tail is shared by TCP and datagram options.
                if old == 'if n < 4 goto invalid':
                    mutate('SockOptsFlow', 'lt n four (refuse (lit 0x16))',
                           'lt n (lit 0x3) (refuse (lit 0x16))')
                if old.startswith('ok = call userOk'):
                    mutate('SockOptsFlow', 'userOk buf four zero (fun', 'userOk buf four one (fun')
                if old.startswith('value = 1'):
                    mutate('SockOptsFlow', 'eq v zero (save v) (save one)',
                           'eq v zero (save v) (save (lit 0x2))')
                harness._assert_repinned_rejected(baseline, law)


if __name__ == '__main__':
    unittest.main()
