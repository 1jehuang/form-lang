"""Payload-only named and TCP stream messages versus Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#include <errno.h>
#include <netinet/in.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int run(int family) {
    int server = socket(family, SOCK_STREAM, 0);
    int tx = socket(family, SOCK_STREAM, 0);
    CHECK(server >= 0 && tx >= 0);
    struct sockaddr_un un = {.sun_family = AF_UNIX};
    struct sockaddr_in in = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    struct sockaddr *addr = (void *)&in;
    socklen_t len = sizeof(in);
    if (family == AF_UNIX) {
        addr = (void *)&un;
        len = 3 + snprintf(un.sun_path + 1, 24, "form-msg-%d", getpid());
    }
    CHECK(!bind(server, addr, len));
    len = family == AF_UNIX ? sizeof(un) : sizeof(in);
    CHECK(!getsockname(server, addr, &len));
    CHECK(!listen(server, 1) && !connect(tx, addr, len));
    int rx = accept(server, NULL, NULL);
    CHECK(rx >= 0);
    struct iovec out[] = {{"ab",2},{NULL,0},{"cde",3}};
    struct msghdr send = {.msg_iov=out,.msg_iovlen=3};
    char text[] = "_______";
    struct iovec dest[] = {{text,1},{text+1,6}};
    struct msghdr recv = {.msg_iov=dest,.msg_iovlen=2,.msg_flags=123};
    CHECK(sendmsg(tx, (void *)1, 0) == -1 && errno == EFAULT);
    struct msghdr bad = {.msg_iov=(void *)1,.msg_iovlen=1};
    CHECK(sendmsg(tx, &bad, 0) == -1 && errno == EFAULT);
    bad.msg_iovlen = 1025;
    CHECK(sendmsg(tx, &bad, 0) == -1 && errno == EMSGSIZE);
    struct iovec invalid = {(void *)1, 1};
    bad.msg_iov = &invalid;
    bad.msg_iovlen = 1;
    CHECK(sendmsg(tx, &bad, 0) == -1 && errno == EFAULT);
    CHECK(recvmsg(rx, &recv, MSG_DONTWAIT) == -1 && errno == EAGAIN);
    CHECK(sendmsg(tx, &send, MSG_NOSIGNAL) == 5);
    CHECK(recvmsg(rx, &recv, MSG_PEEK) == 5 && !strcmp(text,"abcde__"));
    CHECK(!recv.msg_flags && !recv.msg_controllen);
    // Overwrite the second iovec through the first. The frozen target wins.
    dest[0] = (struct iovec){&dest[1], 2};
    dest[1] = (struct iovec){text, 3};
    CHECK(recvmsg(rx, &recv, MSG_WAITALL) == 5 && !memcmp(&dest[1], "ab", 2));
    CHECK(!strcmp(text,"cdede__"));
    CHECK(shutdown(tx, SHUT_WR) == 0);
    recv.msg_iovlen = 1;
    CHECK(recvmsg(rx, &recv, 0) == 0);
    CHECK(sendmsg(tx, &send, MSG_NOSIGNAL) == -1 && errno == EPIPE);
    close(server); close(tx); close(rx);
    puts(text);
    return 0;
}
int main(void) {
    int rc = run(AF_UNIX);
    return rc ? rc : run(AF_INET);
}
'''


class NamedMessages(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'namedmessages'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'cdede__\n' * 2)
        return binary, native, tmp

    def test_linux_abi(self):
        binary, native, tmp = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/namedmessages', binary, '--', '/namedmessages'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        import test_machine
        helper = test_machine.FormApplications
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        for expected, old, new, plan, changed in (
            ('NamedIsolationChecked', 'x = load64 s 152\nif x != 0 goto refuse',
             'x = load64 s 160\nif x != 0 goto refuse', 'read64 socket (lit 0x98) (fun (device',
             'read64 socket (lit 0xa0) (fun (device'),
            ('NamedIsolationChecked', 'x = load64 hdr 40', 'x = load64 hdr 32',
             'read64 hdr (lit 0x28) (fun (control', 'read64 hdr (lit 0x20) (fun (control'),
            ('NamedRangeChecked', 'if size <= room goto span', 'if size <= FLOW_CAP goto span',
             'lt room size', 'lt (lit 0x10000) size'),
            ('NamedRangeChecked', 'call userOk base size access', 'call userOk base size 0',
             'userOk base size access', 'userOk base size (lit 0x0)'),
            ('NamedRangeChecked', 'if access == 0 goto large', 'if access == 1 goto large',
             'eq access z large', 'eq access (lit 0x1) large'),
            ('NamedRangeChecked', 'if size >= 0x8000000000000000 goto large',
             'if size >= 0x4000000000000000 goto large',
             'lt size (lit 0x8000000000000000)', 'lt size (lit 0x4000000000000000)'),
            ('NamedPrefixChecked', 'size = room\nspan:', 'size = FLOW_CAP\nspan:',
             '(span room)', '(span (lit 0x10000))'),
            ('NamedPrefixChecked', 'total = total + size\nnext:', 'total = size\nnext:',
             'next (plus total size)', 'next size'),
            ('NamedRetryChecked', 'if rc > total goto done', 'if rc > FLOW_CAP goto done',
             'lt total rc (ret rc)', 'lt (lit 0x10000) rc (ret rc)'),
            ('ArchFlow_flowMessages_payload', 'if rc > total goto done', 'if rc == total goto done', None, None),
            ('ArchFlow_flowCall_lookup', 'rc = load64 s 176\nif rc != 0 goto unsupported\nlen =',
             'rc = load64 s 168\nif rc != 0 goto unsupported\nlen =', None, None),
        ):
            with self.subTest(change=old):
                baseline = helper._valid_frame(self, 'Flow')
                for module, before, after in [('Flow', old, new), ('StreamFlow', plan, changed)]:
                    if before:
                        src = self.cwd / (module + '.form')
                        text = src.read_text()
                        self.assertEqual(text.count(before), 1)
                        src.write_text(text.replace(before, after))
                # The permission theorem comes first and also fixes the
                # checked continuation. Verify the positive prefix theorem
                # independently on the same two corrupted plans as well.
                if expected == 'NamedPrefixChecked':
                    law = (self.cwd / 'NamedLaw.form').read_text()
                    start = law.index('def NamedPrefixLaw ')
                    end = law.index('def NamedRetryLaw ')
                    probe = self.cwd / 'Prefix.form'
                    probe.write_text('import StreamFlow\n' + law[start:end])
                    result = subprocess.run([test_machine.machine.ROOT / 'form', '--check', probe.name],
                                            cwd=self.cwd, capture_output=True, timeout=30)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stderr, b'declaration NamedPrefixChecked failed type checking\n')
                    expected = 'NamedRangeChecked'
                helper._assert_repinned_rejected(self, baseline, expected.encode())



if __name__ == '__main__':
    unittest.main()
