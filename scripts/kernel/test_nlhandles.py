"""Route netlink handle comparisons and repinned dispatch controls."""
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
#include <errno.h>
#include <fcntl.h>
#include <linux/rtnetlink.h>
#include <net/if.h>
#include <poll.h>
#include <stdio.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
int main(void) {
    int fd = socket(AF_NETLINK, SOCK_RAW | SOCK_NONBLOCK, NETLINK_ROUTE);
    CHECK(fd >= 0);
    struct ifreq lo = {.ifr_name = "lo"};
    CHECK(ioctl(fd, SIOCGIFINDEX, &lo) == 0 && lo.ifr_ifindex == 1);
    int null = open("/dev/null", O_RDONLY);
    CHECK(null >= 0 && ioctl(null, SIOCGIFINDEX, &lo) == -1 && errno == ENOTTY);
    CHECK(close(null) == 0);
    int alias = dup(fd);
    CHECK(alias >= 0);
    struct pollfd p = {.fd = alias, .events = POLLIN | POLLOUT};
    CHECK(poll(&p, 1, 0) == 1 && p.revents == POLLOUT);
    struct { struct nlmsghdr h; struct ifinfomsg link; } req = {
        .h = {.nlmsg_len = sizeof req, .nlmsg_type = RTM_GETLINK,
              .nlmsg_flags = NLM_F_REQUEST | NLM_F_DUMP, .nlmsg_seq = 7}
    };
    CHECK(write(fd, &req, sizeof req) == sizeof req);
    CHECK(close(fd) == 0);
    CHECK(poll(&p, 1, 0) == 1 && (p.revents & POLLIN));
    struct { struct nlmsghdr h; struct ifinfomsg link; char data[8152]; } reply;
    CHECK(read(alias, &reply, sizeof reply) >= (ssize_t)sizeof req);
    CHECK(reply.h.nlmsg_type == RTM_NEWLINK && reply.h.nlmsg_seq == 7);
    CHECK(reply.link.ifi_index == 1 && (reply.link.ifi_flags & IFF_LOOPBACK));
    CHECK(close(alias) == 0);
    for (int i = 0; i < 80; i++) {
        fd = socket(AF_NETLINK, SOCK_RAW | SOCK_NONBLOCK, NETLINK_ROUTE);
        CHECK(fd >= 0);
        p.fd = fd;
        CHECK(poll(&p, 1, 0) == 1 && p.revents == POLLOUT);
        CHECK(close(fd) == 0);
    }
    puts("netlink handles");
    return 0;
}
'''


class NlHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'nlhandles'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'netlink handles\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/nlhandles', binary, '--', '/nlhandles'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=180)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_dispatch(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'
        cases = (
            ('Fd', 'Fd', 'fdCall_controlIO', 'InternetQueryChecked',
             '0x8915 goto internetOnly', '0x8916 goto internetOnly', '0x8915) internet', '0x8916) internet'),
            ('Fd', 'Fd', 'fdCall_controlIO', 'InternetQueryChecked',
             '0x891b goto internetOnly', '0x891c goto internetOnly', '0x891b) internet', '0x891c) internet'),
            ('Fd', 'Fd', 'fdCall_controlIO', 'InternetQueryChecked',
             'tmp = load64 tmp 176', 'tmp = load64 tmp 168', 'read64 sock (lit 0xb0)', 'read64 sock (lit 0xa8)'),
            ('Fd', 'Slot', 'fdDrop', 'HandleCloseChecked',
             '25 goto nlClose', '26 goto nlClose', '0x19) (nlClose', '0x1a) (nlClose'),
            ('Fd', 'FileIO', 'fdTransfer_start', 'HandleTransferChecked',
             '25 goto nlIO', '26 goto nlIO', '0x19) (route nl)', '0x1a) (route nl)'),
            ('Fd', 'FileIO', 'fdIO_dispatch', 'NetVectorChecked',
             '25 goto oneMessage', '26 goto oneMessage', '0x19) singleMessage', '0x1a) singleMessage'),
            ('Fd', 'Fd', 'fdCall_controlIO', 'NetControlChecked',
             '0x8910 goto notty', '0x8911 goto notty', '0x8910) notty', '0x8911) notty'),
            ('Fd', 'Fd', 'fdCall_controlIO', 'NetControlChecked',
             '24 goto interfaceQuery', '23 goto interfaceQuery', '0x18) ask', '0x17) ask'),
            ('Poll', 'Poll', 'fdReady', 'HandleReadinessChecked',
             '25 goto nlReady', '26 goto nlReady', '0x19) (nl desc', '0x1a) (nl desc'),
        )
        current = None
        for module, flow, segment, law, before, after, old, new in cases:
            source = self.cwd / (module + '.form')
            plan = self.cwd / (flow + 'Flow.form')
            code, model = source.read_text(), plan.read_text()

            def check():
                return subprocess.run([FORM, '--proof-frame', source.name, frame],
                                      cwd=self.cwd, capture_output=True, timeout=180)

            # Source, model and pin are restored at the end of each case.
            # Keep the exact admitted baseline for all mutations of this root.
            if current != module:
                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                good = frame.read_bytes()
                self.assertTrue(good)
                current = module
            self.assertEqual(frame.read_bytes(), good)
            self.assertEqual(code.count(before), 1)
            self.assertEqual(model.count(old), 1)
            source.write_text(code.replace(before, after))
            for coordinated in (False, True):
                with self.subTest(before=before, coordinated=coordinated):
                    if coordinated:
                        plan.write_text(model.replace(old, new))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    tag = b'module ' + module.encode() + b' '
                    updated, n = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], pinned)
                    self.assertEqual(n, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    target = law if coordinated else 'ArchFlow_' + segment
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration {target} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            profile.write_bytes(pinned)
            source.write_text(code)
            plan.write_text(model)


if __name__ == '__main__':
    unittest.main()
