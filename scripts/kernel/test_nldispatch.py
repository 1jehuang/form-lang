"""AF_NETLINK routing: Linux comparison and repinned guard mutations."""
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
#include <sys/socket.h>
#include <linux/netlink.h>
#include <unistd.h>
#define SA(x) ((struct sockaddr *)(x))
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERROR(x,e) CHECK((x) == -1 && errno == (e))
static int probe(int type) {
    int fd = socket(AF_NETLINK, type | SOCK_NONBLOCK, NETLINK_ROUTE);
    CHECK(fd >= 0);
    struct sockaddr_nl a = {.nl_family = AF_NETLINK};
    CHECK(bind(fd, SA(&a), sizeof a) == 0);
    int alias = dup(fd);
    CHECK(alias >= 0 && close(fd) == 0);
    socklen_t len = sizeof a;
    CHECK(getsockname(alias, SA(&a), &len) == 0 && len == sizeof a);
    CHECK(a.nl_family == AF_NETLINK && a.nl_pid && !a.nl_groups);
    char byte;
    struct iovec iov = {&byte, 1};
    struct msghdr msg = {.msg_iov = &iov, .msg_iovlen = 1};
    ERROR(recvfrom(alias, &byte, 1, MSG_DONTWAIT, NULL, NULL), EAGAIN);
    ERROR(recvmsg(alias, &msg, MSG_DONTWAIT), EAGAIN);
    ERROR(shutdown(alias, SHUT_RDWR), EOPNOTSUPP);
    CHECK(close(alias) == 0);
    ERROR(recvmsg(alias, &msg, MSG_DONTWAIT), EBADF);
    ERROR(getsockname(alias, SA(&a), &len), EBADF);
    return 0;
}
int main(void) {
    CHECK(probe(SOCK_DGRAM) == 0 && probe(SOCK_RAW) == 0);
    puts("netlink dispatch ok");
    return 0;
}
'''


class NetlinkDispatch(unittest.TestCase):
    def scratch(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def test_linux_abi(self):
        root = self.scratch()
        binary = root / 'nldispatch'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=root, timeout=30)
        self.assertEqual(native, b'netlink dispatch ok\n')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/nldispatch', binary, '--', '/nldispatch'],
                                        cwd=root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_loop_guards(self):
        self.check_mutations('Loop', (
            ('loopCall_create', 'if a == 16 goto netlink', 'if a == 17 goto netlink',
             'eq first (lit 0x10) (nl', 'eq first (lit 0x11) (nl', 'UdpAdmission'),
            ('loopCall_lookup', 'if v == 25 goto netlink', 'if v == 26 goto netlink',
             'eq kind (lit 0x19) (nl', 'eq kind (lit 0x1a) (nl', 'PostLookupChecked'),
        ))

    def test_local_guards(self):
        self.check_mutations('Local', (
            ('localCall_socket', 'if kind == 25 goto netlink', 'if kind == 26 goto netlink',
             'eq kind (lit 0x19) (nl', 'eq kind (lit 0x1a) (nl', 'NetlinkDataChecked'),
            ('localCall_socket', 'nlData frame desc', 'nlData frame a',
             '(nl frame desc ret)', '(nl frame fd ret)', 'NetlinkDataChecked'),
        ))

    def check_mutations(self, name, mutations):
        root = self.scratch()
        deps = [name, 'Architecture', 'Frame', 'Words', name + 'Flow']
        if name == 'Local':
            deps.extend(['ChannelFlow', 'MessageFlow', 'MessageLaw'])
        for module in deps:
            shutil.copyfile(HERE / (module + '.form'), root / (module + '.form'))
        profile = root / 'Architecture.form'
        pinned = profile.read_bytes()
        source = (root / (name + '.form')).read_text()
        flow = (root / (name + 'Flow.form')).read_text()
        frame = root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', (name + '.form'), frame],
                                  cwd=root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, before, after, old, new, law in mutations:
            self.assertEqual(source.count(before), 1)
            self.assertEqual(flow.split('def NetlinkDataLaw')[0].count(old), 1)
            (root / (name + '.form')).write_text(source.replace(before, after))
            for paired in (False, True):
                with self.subTest(segment=segment, change=after, paired=paired):
                    profile.write_bytes(pinned)
                    (root / (name + 'Flow.form')).write_text(flow.replace(old, new, 1) if paired else flow)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(rb'(?m)^module ' + name.encode() + rb' [0-9a-f]{64}$',
                                             b'module ' + name.encode() + b' ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    declaration = law if paired else 'ArchFlow_' + segment
                    self.assertEqual(rejected.stderr,
                                     f'declaration {declaration} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
