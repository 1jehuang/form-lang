"""UDP vector ABI and plan rejection checks."""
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
#include <arpa/inet.h>
#include <sys/socket.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    int s = socket(AF_INET, SOCK_DGRAM, 0), t = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in a = {.sin_family=AF_INET, .sin_addr.s_addr=htonl(INADDR_LOOPBACK)};
    socklen_t n = sizeof a;
    if (s < 0 || bind(t,(void *)&a,n) || getsockname(t,(void *)&a,&n)) return 1;
    char payload[] = "abcdef";
    struct iovec out[] = {{payload,3},{NULL,0},{payload+3,3}};
    struct msghdr m = {.msg_name=&a,.msg_namelen=n,.msg_iov=out,.msg_iovlen=3};
    if (sendmsg(s,&m,0) != 6) return 2;
    struct sockaddr_in from = {0};
    char b[5] = "----";
    struct iovec in[] = {{b,1},{b+1,2}};
    struct msghdr r = {.msg_name=&from,.msg_namelen=n,.msg_iov=in,.msg_iovlen=2};
    if (recvmsg(t,&r,MSG_DONTWAIT|MSG_TRUNC|MSG_PEEK)!=6 || r.msg_flags!=MSG_TRUNC ||
        strcmp(b,"abc-") || r.msg_namelen!=16 || from.sin_family!=AF_INET ||
        !from.sin_port || from.sin_addr.s_addr!=a.sin_addr.s_addr) return 3;
    // Overwrite the second iovec while scattering the first two bytes.
    in[0]=(struct iovec){&in[1],2}; in[1]=(struct iovec){(char *)&in[1]+2,2};
    r.msg_name=NULL; r.msg_namelen=0;
    if (recvmsg(t,&r,MSG_DONTWAIT)!=4 || r.msg_flags!=MSG_TRUNC ||
        memcmp(&in[1],"abcd",4)) return 4;
    r.msg_iovlen=0;
    if (recvmsg(t,&r,MSG_DONTWAIT)!=-1 || errno!=EAGAIN) return 5;
    m.msg_iovlen=r.msg_iovlen=0;
    if (sendmsg(s,&m,0) || recvmsg(t,&r,MSG_DONTWAIT) || r.msg_flags) return 6;
    m.msg_iovlen=1025;
    if (sendmsg(s,&m,0)!=-1 || errno!=EMSGSIZE) return 7;
    puts("datagram vectors ok");
    return 0;
}
'''
class DatagramVec(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'datagramvec'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'datagram vectors ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/datagramvec', binary, '--', '/datagramvec'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        # Mutation and matching CPS change leave only the independent law.
        changes = [
            ('PacketSendChecked', 'call userOk name 16 0', 'call userOk name 16 1',
             'check a n z', 'check a n (lit 0x1)'),
            ('PacketReceiveChecked', 'call userOk name len 1', 'call userOk name len 0',
             'check a b (lit 0x1)', 'check a b z'),
            ('PacketGatherChecked', 'call namedCopy count total 1', 'call namedCopy count total 0',
             'move c t one', 'move c t (lit 0x0)'),
            ('PacketGatherChecked', 'call namedImport vec count 1', 'call namedImport vec count 0',
             'snapshot v c one', 'snapshot v c (lit 0x0)'),
            ('PacketScatterChecked', 'if size > 4080 goto done', 'if size > 4081 goto done',
             'lt (lit 0xff0) s', 'lt (lit 0xff1) s'),
            ('PacketScatterChecked', 'call namedCopy count size 0', 'call namedCopy count total 0',
             'move c s z', 'move c t z'),
            ('PacketGuardChecked', 'if ok != 16 goto notSocket', 'if ok != 15 goto notSocket',
             'eq kind (lit 0x10)', 'eq kind (lit 0xf)'),
            ('PacketGuardChecked', 'receive:\n' 'ok = call userOk hdr 56 1',
             'receive:\n' 'ok = call userOk hdr 56 0',
             'check (lit 0x1) (receive', 'check (lit 0x0) (receive'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Flow', 'Frame', 'NamedLaw', 'UnixRightsLaw', 'UplinkLaw', 'StreamFlow',
                         'PacketLaw', 'PacketFlow', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Flow.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for declaration, old, new, before, after in changes:
                with self.subTest(declaration=declaration, source=old):
                    profile.write_text(pinned)
                    code = (HERE / 'Flow.form').read_text()
                    self.assertEqual(code.count(old), 1)
                    (root / 'Flow.form').write_text(code.replace(old, new))
                    plan = (HERE / 'PacketFlow.form').read_text()
                    self.assertEqual(plan.count(before), 1)
                    (root / 'PacketFlow.form').write_text(plan.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr.decode())
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(r'(?m)^module Flow [0-9a-f]{64}$',
                                             'module Flow ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {declaration} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
