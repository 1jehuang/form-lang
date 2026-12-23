"""Socket creator and routing checks."""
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
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#include <stdio.h>
#include <arpa/inet.h>
static int peer(int fd, pid_t creator) {
    struct ucred c = {0};
    socklen_t n = sizeof c;
    return !getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &c, &n) &&
           n == sizeof c && c.pid == creator;
}
int main(void) {
    pid_t creator = getpid();
    int f[2], status;
    for (int i = 0; i < 2; i++) {
        if (socketpair(AF_UNIX, i ? SOCK_SEQPACKET : SOCK_STREAM, 0, f)) return 1;
        pid_t child = fork();
        if (!child) {
            if (!peer(f[0], creator) || !peer(f[1], creator)) _exit(2);
            close(f[0]); close(f[1]);
            if (socketpair(AF_UNIX, SOCK_STREAM, 0, f)) _exit(3);
            _exit(peer(f[1], getpid()) ? 0 : 4);
        }
        if (child < 0 || waitpid(child, &status, 0) != child || status) return 5;
        close(f[0]);
        if (!peer(f[1], creator)) return 6;
        close(f[1]);
    }
    int s = socket(AF_INET, SOCK_DGRAM, 0), t = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in a = {.sin_family=AF_INET, .sin_addr.s_addr=htonl(INADDR_LOOPBACK)};
    socklen_t len = sizeof a;
    if (bind(t, (void *)&a, len) || getsockname(t, (void *)&a, &len)) return 7;
    char b = 'x';
    struct iovec v = {&b,1};
    struct msghdr m = {.msg_name=&a,.msg_namelen=len,.msg_iov=&v,.msg_iovlen=1};
    if (sendmsg(s,&m,0) != 1) return 8;
    b = 0;
    m.msg_name = NULL; m.msg_namelen = 0;
    if (recvmsg(t,&m,MSG_DONTWAIT) != 1 || b != 'x') return 9;
    puts("socket wire ok");
    return 0;
}
'''
class SocketWire(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'socketwire'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'socket wire ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/socketwire', binary, '--', '/socketwire'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        # A paired change bypasses plain plan equality but not the independent law.
        changes = [
            ('LocalDatagram', 'result = call udpMessages frame', 'result = call udpMessages nr', 'LocalFlow',
             'packet frame (fun (v : V)', 'packet nr (fun (v : V)'),
            ('LocalDatagram', 'result = call udpCall frame', 'result = call udpCall nr', 'LocalFlow',
             'datagram frame (fun (v : V)', 'datagram nr (fun (v : V)'),
            ('LocalCreator', 'store64 q x 64', 'store64 q a 64', 'ChannelFlow',
             'write64 (plus p (lit 0x48)) (lit 0x40) pid', 'write64 (plus p (lit 0x48)) (lit 0x40) a'),
            ('LocalSource', 'pid = load64 sock 64', 'pid = load64 sock 48', 'LocalFlow',
             'read64 sock (lit 0x40)', 'read64 sock (lit 0x30)'),
            ('LocalRoute', 'if kind == 11 goto messages', 'if kind == 10 goto messages', 'LocalFlow',
             'eq kind (lit 0xb) (messages frame', 'eq kind (lit 0xa) (messages frame'),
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
                    for module in ("ChannelFlow", "LocalFlow"):
                        plan = (HERE / (module + ".form")).read_text()
                        if module == paired[0]:
                            body, laws = plan.split("Law : Prop :=", 1)
                            self.assertEqual(body.count(paired[1]), 1)
                            plan = body.replace(*paired[1:]) + "Law : Prop :=" + laws
                        (root / (module + ".form")).write_text(plan)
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
