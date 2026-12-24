"""Packet socketpair head tags across wrap, descriptor reuse and truncation."""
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
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr,"line %d errno %d\n",__LINE__,errno); return 1; } } while (0)

static int packet(int fd, int pid, int n, int peek) {
    union { struct cmsghdr h; char bytes[32]; } buf;
    unsigned char first = 0;
    struct iovec io = {&first,1};
    struct msghdr m = {.msg_iov=&io, .msg_iovlen=1, .msg_control=&buf, .msg_controllen=32};
    CHECK(recvmsg(fd, &m, MSG_DONTWAIT|MSG_TRUNC|peek) == n);
    CHECK(!n || first == (pid & 255));
    CHECK(m.msg_flags == (n > 1 ? MSG_TRUNC : 0) && m.msg_controllen == 32);
    CHECK(buf.h.cmsg_type == SCM_CREDENTIALS && buf.h.cmsg_level == SOL_SOCKET && buf.h.cmsg_len == 28);
    struct ucred cred;
    memcpy(&cred, CMSG_DATA(&buf.h), sizeof cred);
    CHECK(cred.pid == pid && cred.uid == getuid() && cred.gid == getgid());
    return 0;
}

static int run(int style, int guest) {
    int fd[2], one = 1, me = getpid();
    unsigned char bytes[4092];
    memset(bytes, me, sizeof bytes);
    CHECK(!socketpair(AF_UNIX, style|SOCK_NONBLOCK, 0, fd));
    CHECK(!setsockopt(fd[1], SOL_SOCKET, SO_PASSCRED, &one, sizeof one));
    // Move the head to 65532. A child publishes at the final tag; its
    // payload starts after wrap. The next send has a different writer.
    for (int i=0;i<16;++i) {
        int n = i == 15 ? 4088 : 4092;
        CHECK(write(fd[0], bytes, n) == n);
        CHECK(!packet(fd[1], me, n, 0));
    }
    int child = fork();
    CHECK(child >= 0);
    if (!child) {
        bytes[0] = getpid();
        _exit(send(fd[0], bytes, 7, 0) == 7 ? 0 : 1);
    }
    int status = -1;
    CHECK(waitpid(child, &status, 0) == child && !status);
    CHECK(send(fd[0], bytes, 0, 0) == 0);
    CHECK(write(fd[0], bytes, 1) == 1);
    if (guest) {
        // Form rejects an invalid control destination before draining.
        struct msghdr bad = {.msg_control=(void*)1, .msg_controllen=16};
        CHECK(recvmsg(fd[1], &bad, 0) == -1 && errno == EFAULT);
    }
    CHECK(!packet(fd[1], child, 7, MSG_PEEK));
    CHECK(!packet(fd[1], child, 7, 0));
    CHECK(!packet(fd[1], me, 0, 0));
    CHECK(!packet(fd[1], me, 1, 0));
    CHECK(recv(fd[1], bytes, sizeof bytes, 0) == -1 && errno == EAGAIN);
    // Exercise the opposite ring too, including after slot reuse.
    CHECK(!setsockopt(fd[0], SOL_SOCKET, SO_PASSCRED, &one, sizeof one));
    CHECK(write(fd[1], bytes, 1) == 1);
    CHECK(!packet(fd[0], me, 1, 0));
    CHECK(recv(fd[0], bytes, sizeof bytes, 0) == -1 && errno == EAGAIN);
    CHECK(!close(fd[0]) && !close(fd[1]));
    return 0;
}

int main(int argc, char **argv) {
    CHECK(!run(SOCK_DGRAM, argc > 1));
    CHECK(!run(SOCK_SEQPACKET, argc > 1));
    puts("packet stamp wrap ok");
    return 0;
}
'''


class PairStamp(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'stamp'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], check=True,
                       input=PROBE.encode(), timeout=30)
        output = subprocess.check_output([binary], cwd=binary.parent, timeout=10)
        self.assertEqual(output, b'packet stamp wrap ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/stamp', binary, '--', '/stamp', 'guest'],
                                        cwd=binary.parent, capture_output=True,
                                        stdin=subprocess.DEVNULL, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        cases = [
            ('PairStorage', 'p = call kAlloc 266432', 'p = call kAlloc 266392',
             'alloc (lit 0x410c0)', 'alloc (lit 0x41098)'),
            ('PairReset', 'r = r + 131096', 'r = r + 131072',
             'plus ring (lit 0x20018)', 'plus ring (lit 0x20000)'),
            ('PairReset', 'store64 q r 56\nstore64 r 0', 'store64 q r 56\nstore64 r 1',
             'write64 peerRing (lit 0x10000) z', 'write64 peerRing (lit 0x10000) (lit 0x1)'),
            ('PairTagged', 'call pairStamp p q head', 'call pairStamp q p head',
             'pairStamp p q head', 'pairStamp q p head'),
            ('PairPreflight', 'if size < 16 goto ready', 'if size < 17 goto ready',
             'bound (lit 0x428) (lit 0x10)', 'bound (lit 0x428) (lit 0x11)'),
            ('PairDrain', 'if used == 0 goto publish', 'if used == 1 goto publish',
             'eq used9 (lit 0x0)', 'eq used9 (lit 0x1)'),
            ('PairDrain', 'n = len + 7\nn = n &', 'n = len + 6\nn = n &',
             'plus len10 (lit 0x7)', 'plus len10 (lit 0x6)'),
        ]
        check_repinned(self, cases, [('Local', 'ChannelFlow'), ('MultiMsg', 'MessageFlow')])


def check_repinned(self, cases, units):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp)
        for name in ('Architecture', 'Words', 'Frame', 'Local', 'ChannelFlow', 'LocalFlow',
                     'MultiMsg', 'MultiMsgFlow', 'MultiMsgLaw', 'MessageFlow', 'MessageLaw'):
            shutil.copyfile(HERE / (name + '.form'), d / (name + '.form'))
        profile = d / 'Architecture.form'
        pinned = profile.read_text()
        frame = d / 'proof'
        for unit, plan in units:
            code = d / (unit + '.form')
            model = d / (plan + '.form')
            source, flow = code.read_text(), model.read_text()
            original, mark, laws = flow.partition('# Packet credential obligations' if unit == 'Local'
                                                  else '# No dequeue without')
            self.assertTrue(mark)

            def check():
                return subprocess.run([FORM, '--proof-frame', code.name, frame], cwd=d,
                                      capture_output=True, timeout=30)

            profile.write_text(pinned)
            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            keep = frame.read_bytes()
            for law, old, new, before, after in cases:
                if (unit == 'MultiMsg') != (law in ('PairPreflight', 'PairDrain')):
                    continue
                with self.subTest(law=law, change=new):
                    self.assertEqual(source.count(old), 1)
                    self.assertEqual(original.count(before), 2 if 'len10' in before else 1)
                    code.write_text(source.replace(old, new))
                    model.write_text(original.replace(before, after) + mark + laws)
                    profile.write_text(pinned)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(r'(?m)^module ' + unit + r' [0-9a-f]{64}$',
                                             'module ' + unit + ' ' + digest[1].decode(), pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    bad = check()
                    self.assertEqual(bad.returncode, 1)
                    self.assertEqual(bad.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), keep)


if __name__ == '__main__':
    unittest.main()
