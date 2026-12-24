"""Compare AF_UNIX identities and option copy bounds with native Linux."""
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

static int meta(int fd, int domain, int type, int protocol) {
    int opts[] = {SO_DOMAIN, SO_TYPE, SO_PROTOCOL};
    int expected[] = {domain, type, protocol};
    for (int i = 0; i < 3; i++) {
        int value = -1;
        socklen_t len = sizeof value;
        REQUIRE(!getsockopt(fd, SOL_SOCKET, opts[i], &value, &len));
        REQUIRE(len == sizeof value && value == expected[i]);
    }
    int on = 1;
    socklen_t len = sizeof on;
    if (domain == AF_UNIX) {
        REQUIRE(setsockopt(fd, SOL_TCP, TCP_NODELAY, &on, len) == -1 && errno == EOPNOTSUPP);
        REQUIRE(getsockopt(fd, SOL_TCP, TCP_NODELAY, &on, &len) == -1 && errno == EOPNOTSUPP);
    } else {
        REQUIRE(!setsockopt(fd, SOL_TCP, TCP_NODELAY, &on, len));
        on = 0;
        REQUIRE(!getsockopt(fd, SOL_TCP, TCP_NODELAY, &on, &len) && on == 1);
    }
    return 0;
}

static int peer(int fd, pid_t pid) {
    struct ucred expected = {pid, geteuid(), getegid()};
    for (socklen_t requested = 0; requested <= 16; requested++) {
        unsigned char out[18];
        memset(out, 0xa5, sizeof out);
        socklen_t len = requested, count = requested < sizeof expected ? requested : sizeof expected;
        REQUIRE(!getsockopt(fd, SOL_SOCKET, SO_PEERCRED, out + 1, &len));
        REQUIRE(len == count && !memcmp(out + 1, &expected, count));
        REQUIRE(out[0] == 0xa5);
        for (size_t i = count + 1; i < sizeof out; i++) REQUIRE(out[i] == 0xa5);
    }
    return 0;
}

int main(void) {
    int pair[2], seq[2];
    pid_t parent = getpid();
    REQUIRE(!socketpair(AF_UNIX, SOCK_STREAM, 0, pair));
    REQUIRE(!socketpair(AF_UNIX, SOCK_SEQPACKET, 0, seq));
    REQUIRE(!meta(pair[0], AF_UNIX, SOCK_STREAM, 0));
    REQUIRE(!meta(seq[1], AF_UNIX, SOCK_SEQPACKET, 0));
    REQUIRE(!peer(pair[0], parent) && !peer(seq[1], parent));
    socklen_t len = 12;
    int out[3];
    REQUIRE(getsockopt(pair[0], SOL_SOCKET, SO_PEERCRED, (void *)1, &len) == -1 && errno == EFAULT);
    REQUIRE(getsockopt(pair[0], SOL_SOCKET, SO_PEERCRED, out, (void *)1) == -1 && errno == EFAULT);
    len = 0;
    REQUIRE(!getsockopt(pair[0], SOL_SOCKET, SO_PEERCRED, (void *)1, &len) && !len);
    len = (socklen_t)-1;
    REQUIRE(getsockopt(pair[0], SOL_SOCKET, SO_PEERCRED, out, &len) == -1 && errno == EINVAL);
    int tcp = socket(AF_INET, SOCK_STREAM, 0);
    REQUIRE(!meta(tcp, AF_INET, SOCK_STREAM, IPPROTO_TCP));
    int listener = socket(AF_UNIX, SOCK_STREAM, 0);
    REQUIRE(!meta(listener, AF_UNIX, SOCK_STREAM, 0));
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    int size = offsetof(struct sockaddr_un, sun_path) + 1 +
        snprintf(addr.sun_path + 1, 24, "sockcred-%d", parent);
    REQUIRE(!bind(listener, (void *)&addr, size) && !listen(listener, 1));
    pid_t child = fork();
    REQUIRE(child >= 0);
    if (!child) {
        int client = socket(AF_UNIX, SOCK_STREAM, 0);
        REQUIRE(!connect(client, (void *)&addr, size));
        REQUIRE(!peer(client, parent) && !peer(pair[1], parent));
        _exit(0);
    }
    int status;
    REQUIRE(waitpid(child, &status, 0) == child && status == 0);
    int accepted = accept(listener, NULL, NULL);
    REQUIRE(!meta(accepted, AF_UNIX, SOCK_STREAM, 0));
    REQUIRE(!peer(accepted, child));
    puts("socket options and credentials ok");
    return 0;
}
'''


class SocketCred(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'socketcred'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=tmp.name, check=True, timeout=30)
        result = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(result, b'socket options and credentials ok\n')
        return binary, result

    def test_linux(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/socketcred', binary, '--', '/socketcred'],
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

        for law, old, new, match, replacement in (
            (b'ArchFlow_optionCall_select', 'if family != 0 goto unsupported',
             'if family == 0 goto unsupported', None, None),
            (b'ArchFlow_optionCall_select', 'value = 6\n', 'value = 7\n', None, None),
            (b'ArchFlow_optionCall_credential', 'store8 buf value 4', 'store8 buf 233 4', None, None),
            (b'SocketCredSource', 'pid = load64 sock 264', 'pid = load64 sock 256',
             'read64 sock (lit 0x108)', 'read64 sock (lit 0x100)'),
            (b'SocketCredSource', 'if family == 0 goto unsupported', 'if family == 1 goto unsupported',
             'eq tag (lit 0x0)', 'eq tag (lit 0x1)'),
            (b'SocketCredBounds', 'if pid == 0 goto unsupported', 'if pid == 1 goto unsupported',
             'eq pid zero unsupported', 'eq pid one unsupported'),
            (b'SocketCredBounds', 'peerCopy:\nok = call userOk buf n 1',
             'peerCopy:\nok = call userOk buf n 0', 'writable buf count (byte',
             '(fun (rest : R) => userOk buf count zero (fun (ok : V) => eq ok zero (ret (wrap zero (lit 0xe))) rest)) (byte'),
            (b'SocketCredBounds', 'if n == 8 goto finish', 'if n == 9 goto finish',
             'byte (lit 0x7) zero (lit 0x8)', 'byte (lit 0x7) zero (lit 0x9)'),
            (b'SocketCredBounds', 'n = 12\npeerCopy:', 'n = 13\npeerCopy:',
             'copy (lit 0xc)', 'copy (lit 0xd)'),
        ):
            with self.subTest(mutation=new):
                baseline = harness._valid_frame('SockOpts')
                mutate('SockOpts', old, new)
                if match is not None:
                    mutate('SockOptsFlow', match, replacement)
                harness._assert_repinned_rejected(baseline, law)


if __name__ == '__main__':
    unittest.main()
