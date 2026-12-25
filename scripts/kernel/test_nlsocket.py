"""Socket port lifetime, kernel peers, name truncation and repinned flow changes."""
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
PROBE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/netlink.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failed line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(x, e) CHECK((x) == -1 && errno == e)
#define ADDR(x) (struct sockaddr *)&(x), sizeof(x)

int main(int argc, char **argv) {
    int guest = argc == 2;
    FAIL(socket(AF_NETLINK, SOCK_STREAM, NETLINK_ROUTE), ESOCKTNOSUPPORT);
    int a = socket(AF_NETLINK, SOCK_RAW | SOCK_NONBLOCK | SOCK_CLOEXEC, NETLINK_ROUTE);
    int b = socket(AF_NETLINK, SOCK_DGRAM, NETLINK_ROUTE);
    CHECK(a >= 0 && b >= 0 && (fcntl(a, F_GETFD) & FD_CLOEXEC) && (fcntl(a, F_GETFL) & O_NONBLOCK));
    struct sockaddr_nl sa = { .nl_family = AF_NETLINK }, x;
    socklen_t size = sizeof(x);
    CHECK(!getsockname(a, (void *)&x, &size) && size == sizeof(x));
    CHECK(x.nl_family == AF_NETLINK && x.nl_pid == 0 && !x.nl_groups);
    CHECK(!bind(a, ADDR(sa)) && !getsockname(a, (void *)&x, &size));
    CHECK(x.nl_pid == getpid() && !x.nl_groups);
    CHECK(!bind(a, ADDR(x)));
    FAIL(bind(a, ADDR(sa)), EINVAL);
    FAIL(bind(b, ADDR(x)), EADDRINUSE);
    CHECK(!connect(b, ADDR(sa)));
    struct sockaddr_nl local;
    CHECK(!getsockname(b, (void *)&local, &size) && local.nl_pid && local.nl_pid != x.nl_pid);
    CHECK(!getpeername(b, (void *)&local, &size) && !local.nl_pid && !local.nl_groups);
    memset(&local, 0xa5, sizeof(local));
    size = 2;
    CHECK(!getsockname(a, (void *)&local, &size) && size == sizeof(local));
    CHECK(local.nl_family == AF_NETLINK && local.nl_pid == 0xa5a5a5a5);
    int copy = dup(a);
    CHECK(copy >= 0 && !close(a));
    int c = socket(AF_NETLINK, SOCK_RAW, NETLINK_ROUTE);
    CHECK(c >= 0);
    FAIL(bind(c, ADDR(x)), EADDRINUSE);
    CHECK(!close(copy));
    CHECK(!bind(c, ADDR(x)));
    struct pollfd ready = { .fd = c, .events = POLLIN | POLLOUT };
    CHECK(poll(&ready, 1, 0) == 1 && ready.revents == POLLOUT);
    // A same-port bind replaces the mask. Membership options use 1-based IDs.
    unsigned words[2] = {~0u, ~0u};
    size = sizeof(words);
    CHECK(!getsockopt(c, SOL_NETLINK, NETLINK_LIST_MEMBERSHIPS, words, &size));
    CHECK(!size && words[0] == ~0u);
    x.nl_groups = 1;
    CHECK(!bind(c, ADDR(x)));
    int alias = dup(c), group = 5;
    CHECK(alias >= 0 && !setsockopt(alias, SOL_NETLINK, NETLINK_ADD_MEMBERSHIP, &group, sizeof(group)));
    CHECK(!close(alias));
    size = sizeof(local);
    CHECK(!getsockname(c, (void *)&local, &size) && local.nl_pid == x.nl_pid && local.nl_groups == 17);
    for (unsigned len = 3; len <= 8; ++len) {
        words[0] = words[1] = ~0u;
        size = len;
        CHECK(!getsockopt(c, SOL_NETLINK, NETLINK_LIST_MEMBERSHIPS, words, &size));
        CHECK(size == 8 && words[0] == (len < 4 ? ~0u : 17u) && words[1] == (len < 8 ? ~0u : 0u));
    }
    CHECK(!setsockopt(c, SOL_NETLINK, NETLINK_DROP_MEMBERSHIP, &group, sizeof(group)));
    CHECK(!getsockopt(c, SOL_NETLINK, NETLINK_LIST_MEMBERSHIPS, words, &size));
    CHECK(size == 8 && words[0] == 1);
    x.nl_groups = 0;
    CHECK(!bind(c, ADDR(x)));
    CHECK(!getsockopt(c, SOL_NETLINK, NETLINK_LIST_MEMBERSHIPS, words, &size));
    CHECK(size == 8 && !words[0] && !words[1]);
    CHECK(!close(b) && !close(c));
    if (guest) {
        int slots[16];
        FAIL(socket(AF_NETLINK, SOCK_DGRAM, NETLINK_USERSOCK), EPROTONOSUPPORT);
        for (int i=0; i<16; ++i) {
            slots[i] = socket(AF_NETLINK, SOCK_DGRAM, NETLINK_ROUTE);
            CHECK(slots[i] >= 0 && !bind(slots[i], ADDR(sa)));
        }
        FAIL(socket(AF_NETLINK, SOCK_RAW, 0), ENOBUFS);
        for (int i=0; i<16; ++i) CHECK(close(slots[i]) == 0);
        c = socket(AF_NETLINK, SOCK_RAW, 0);
        CHECK(c >= 0 && !getsockname(c, (void *)&local, &size) && !local.nl_pid);
        FAIL(bind(c, (void *)&sa, 11), EINVAL);
        sa.nl_groups = 0x20000000u;  // first unsupported ROUTE bit
        group = 30;
        FAIL(setsockopt(c, SOL_NETLINK, NETLINK_ADD_MEMBERSHIP, &group, sizeof(group)), EINVAL);
        FAIL(bind(c, ADDR(sa)), EOPNOTSUPP);
        size = sizeof(local);
        CHECK(!getsockname(c, (void *)&local, &size) && !local.nl_pid && !local.nl_groups);
        FAIL(connect(c, ADDR(x)), EOPNOTSUPP);
        CHECK(!close(c));
    }
    puts("route socket lifetime ok");
    return 0;
}
"""


class NlSocket(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'nlsocket'
        subprocess.run(['cc', '-Wall', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def native(self):
        exe = self.probe()
        result = subprocess.run([exe], cwd=exe.parent, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'route socket lifetime ok\n'),
                         result.stderr)
        return exe, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        exe, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                r = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--elf', '/nlsocket', exe, '--', '/nlsocket', 'guest'],
                                   cwd=exe.parent, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=45)
                self.assertEqual((r.returncode, r.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output + b'\nForm Kernel: exit 0x0 \n'),
                                 r.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for peer in HERE.glob('*.form'):
                shutil.copyfile(peer, root / peer.name)
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'NlSocket.form', frame],
                                      cwd=root, capture_output=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, guard, change in (
                ('NlBindCommit', 'store32 h groups 52', 'store32 h groups 56',
                 'write32 h (lit 0x34) groups', 'write32 h (lit 0x38) groups'),
                ('NlWords', 'if n < 8 goto listSize', 'if n < 7 goto listSize',
                 'lt n (lit 0x8) done high', 'lt n (lit 0x7) done high'),
                ('NlGroupBit', 'if value > 29 goto invalid', 'if value > 30 goto invalid',
                 'lt (lit 0x1d) g', 'lt (lit 0x1e) g'),
                ('NlAddress', 'if groups > 0x1fffffff goto unsupported', 'if groups > 0x3fffffff goto unsupported',
                 'lt (lit 0x1fffffff) t8', 'lt (lit 0x3fffffff) t8'),
                ('NlAdmit', 'if fd != 16 goto family', 'if fd != 15 goto family',
                 'eq fd (lit 0x10)', 'eq fd (lit 0xf)'),
                ('NlProtocol', 'if b != 0 goto unknown', 'if b != 1 goto unknown',
                 'eq (band b (lit 0xffffffff)) (lit 0x0)', 'eq (band b (lit 0xffffffff)) (lit 0x1)'),
                ('NlSlot', 'if h < endPos goto scan', 'if h < num goto scan',
                 'lt (plus h (lit 0x200)) endPos', 'lt (plus h (lit 0x200)) num'),
                ('NlInstalled', 'call fdInstall num 0 flags 25', 'call fdInstall num 0 flags 24',
                 '(lit 0x19) (fun (result15', '(lit 0x18) (fun (result15'),
                ('NlInstalled', 'call kZero h 512', 'call kZero h 256',
                 'kZero h (lit 0x200)', 'kZero h (lit 0x100)'),
                ('NlRelease', 'store64 h 0 8', 'store64 h 0 16',
                 'write64 h2 (lit 0x8)', 'write64 h2 (lit 0x10)'),
                ('NlPoll', 'return 260', 'return 325', 'ret (lit 0x104)', 'ret (lit 0x145)'),
                ('NlConflict', 'if found == port goto busy', 'if found == 0 goto busy',
                 'eq found6 port', 'eq found6 (lit 0x0)'),
                ('NlRetry', 'if port < 0xffffffff goto probe', 'if port < 0x1ffffffff goto probe',
                 'lt (plus port (lit 0x1)) (lit 0xffffffff)', 'lt (plus port (lit 0x1)) (lit 0x1ffffffff)'),
                ('NlAddress', 'if n < 12 goto invalid', 'if n < 4 goto invalid',
                 'lt n (lit 0xc)', 'lt n (lit 0x4)'),
                ('NlAddress', 't = load32 buf 8', 't = load32 buf 0',
                 'read32 buf (lit 0x8)', 'read32 buf (lit 0x0)'),
                ('NlPeer', 'if port != prev goto invalid', 'if port != 0 goto invalid',
                 'eq port prev13', 'eq port (lit 0x0)'),
                ('NlName', 'store32 addrBuf 0 8', 'store32 addrBuf 1 8',
                 'write32 nlAddress (lit 0x8) (lit 0x0)', 'write32 nlAddress (lit 0x8) (lit 0x1)'),
            ):
                with self.subTest(law=law, old=old):
                    profile.write_bytes(pinned)
                    for name, before, after in (('NlSocket.form', old, new), ('NlSocketFlow.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module NlSocket [0-9a-f]{64}$',
                                             b'module NlSocket ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
