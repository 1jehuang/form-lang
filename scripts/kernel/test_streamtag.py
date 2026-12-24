"""Named stream credentials across writers and ring wrap."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
PROBE = r'''
#define _GNU_SOURCE
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("failure line %d\n", __LINE__); return 1; } } while (0)
static int receive(int fd, int flags, const char *data, int pid) {
    char buf[32];
    union { struct cmsghdr h; unsigned char bytes[32]; } c = {0};
    struct iovec v = {buf, sizeof buf};
    struct msghdr msg = {.msg_control=c.bytes, .msg_controllen=sizeof c, .msg_iov=&v, .msg_iovlen=1};
    size_t n = strlen(data);
    CHECK(recvmsg(fd, &msg, flags) == (ssize_t)n && !memcmp(buf, data, n));
    CHECK(!msg.msg_flags && msg.msg_controllen == 32);
    CHECK(c.h.cmsg_level == SOL_SOCKET && c.h.cmsg_type == SCM_CREDENTIALS && c.h.cmsg_len == 28);
    struct ucred cred;
    memcpy(&cred, c.bytes+16, sizeof cred);
    CHECK(cred.pid == pid && cred.uid == getuid() && cred.gid == getgid());
    return 0;
}
int main(void) {
    int server = socket(AF_UNIX, SOCK_STREAM, 0), tx = socket(AF_UNIX, SOCK_STREAM, 0);
    struct sockaddr_un addr = {.sun_family=AF_UNIX};
    int pid = getpid(), yes = 1, no = 0;
    memcpy(addr.sun_path+1, "tag", 3);
    memcpy(addr.sun_path+4, &pid, 4);
    CHECK(bind(server, (void *)&addr, 10) == 0 && listen(server, 1) == 0);
    CHECK(connect(tx, (void *)&addr, 10) == 0);
    int rx = accept(server, NULL, NULL);
    CHECK(rx >= 0 && setsockopt(rx, SOL_SOCKET, SO_PASSCRED, &yes, 4) == 0);
    static char pad[4096];
    for (int i=0; i<16; i++) {
        int n = i == 15 ? 4094 : 4096;
        CHECK(write(tx, pad, n) == n && read(rx, pad, n) == n);
    }
    CHECK(write(tx, "abc", 3) == 3);
    int child = fork(), status;
    CHECK(child >= 0);
    if (!child) _exit(write(tx, "defg", 4) != 4);
    CHECK(waitpid(child, &status, 0) == child && status == 0);
    CHECK(write(tx, "hi", 2) == 2);
    CHECK(!receive(rx, MSG_PEEK, "abc", pid));
    CHECK(!receive(rx, 0, "abc", pid));
    CHECK(!receive(rx, MSG_PEEK, "defg", child));
    CHECK(!receive(rx, 0, "defg", child));
    CHECK(!receive(rx, 0, "hi", pid));
    CHECK(setsockopt(rx, SOL_SOCKET, SO_PASSCRED, &no, 4) == 0);
    CHECK(setsockopt(tx, SOL_SOCKET, SO_PASSCRED, &yes, 4) == 0);
    CHECK(write(tx, "jk", 2) == 2);
    CHECK(setsockopt(rx, SOL_SOCKET, SO_PASSCRED, &yes, 4) == 0);
    CHECK(!receive(rx, 0, "jk", pid));
    puts("streamtag ok");
    return 0;
}
'''


class StreamTag(unittest.TestCase):
    def test_native(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            binary = Path(tmp) / 'streamtag'
            subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                           input=PROBE.encode(), check=True, timeout=30)
            native = subprocess.run([binary], cwd=tmp, capture_output=True, timeout=10)
            self.assertEqual((native.returncode, native.stdout), (0, b'streamtag ok\n'))

    def test_repinned(self):
        changes = [
            ('TagStampChecked', '0 -% 105', '0 -% 104', 'wrap z (lit 0x69)', 'wrap z (lit 0x68)'),
            ('TagStampChecked', 'store64 v tags', 'store64 v pid',
             'write64 v z fresh', 'write64 v z pid'),
            ('TagStampChecked', 'pid = pid | t', 'pid = pid & t', 'bor tx rx', 'band tx rx'),
            ('TagWriteChecked', 'pos & 65535', 'pos & 32767',
             'band pos (lit 0xffff)', 'band pos (lit 0x7fff)'),
            ('TagLimitChecked', 'i = 1', 'i = 2', 'head pid (lit 0x1)', 'head pid (lit 0x2)'),
            ('TagScanChecked', 'if i >= used', 'if i >= n', 'lt i used', 'lt i n'),
            ('TagScanChecked', 'return i', 'return n', '(ret i)', '(ret n)'),
            ('TagDeliverChecked', 'delta = span', 'delta = 0', '(lookup span)', '(lookup z)'),
            ('TagDeliverChecked', 'store32 ring pid 65544', 'store32 ring pid 65540',
             'write32 ring (lit 0x10008)', 'write32 ring (lit 0x10004)'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'StreamTag', 'StreamTagFlow', 'StreamTagLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'StreamTag.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for declaration, old, new, before, after in changes:
                with self.subTest(declaration=declaration, source=old):
                    profile.write_text(pinned)
                    code = (HERE / 'StreamTag.form').read_text()
                    self.assertEqual(code.count(old), 1)
                    (root / 'StreamTag.form').write_text(code.replace(old, new))
                    plan = (HERE / 'StreamTagFlow.form').read_text()
                    self.assertEqual(plan.count(before), 1)
                    (root / 'StreamTagFlow.form').write_text(plan.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr.decode())
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(r'(?m)^module StreamTag [0-9a-f]{64}$',
                                             'module StreamTag ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {declaration} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
