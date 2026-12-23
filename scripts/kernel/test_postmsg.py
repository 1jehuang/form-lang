"""AF_UNIX datagram vectors and credential prefixes vs Linux."""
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
#include <sys/un.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("failure line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
int main(void) {
    int tx = socket(AF_UNIX, SOCK_DGRAM, 0), rx = socket(AF_UNIX, SOCK_DGRAM, 0);
    int yes = 1, pid = getpid();
    struct sockaddr_un dst = {.sun_family=AF_UNIX};
    memcpy(dst.sun_path+1,"postmsg",7);
    memcpy(dst.sun_path+8,&pid,4);
    struct sockaddr_un src = dst;
    src.sun_path[1] = 's';
    CHECK(tx >= 0 && rx >= 0 && bind(rx,(void *)&dst,14) == 0 && bind(tx,(void *)&src,14) == 0);
    CHECK(setsockopt(rx,SOL_SOCKET,SO_PASSCRED,&yes,sizeof yes) == 0);
    struct iovec out[] = {{"ab",2},{NULL,0},{"cdef",4}};
    struct msghdr m = {.msg_name=&dst,.msg_namelen=14,.msg_iov=out,.msg_iovlen=3};
    CHECK(sendmsg(tx,&m,MSG_NOSIGNAL) == 6);
    struct ucred expected = {pid,getuid(),getgid()};
    int rooms[] = {0,15,16,20,27,28,31,32,48};
    for (unsigned i=0;i<sizeof rooms/sizeof *rooms;i++) {
        int room = rooms[i];
        unsigned char from[16], b[4];
        union {struct cmsghdr header; unsigned char bytes[48];} c;
        memset(&c,0xa5,sizeof c);
        memset(from,0xa5,sizeof from);
        memset(b,0xa5,sizeof b);
        struct iovec in[] = {{b,1},{b+1,2}};
        struct msghdr r = {.msg_name=from,.msg_namelen=5,.msg_iov=in,.msg_iovlen=2,
                           .msg_control=c.bytes,.msg_controllen=room};
        int flags = MSG_CMSG_CLOEXEC | (room == 48 ? 0 : MSG_PEEK|MSG_TRUNC);
        CHECK(recvmsg(rx,&r,flags) == (room == 48 ? 3 : 6));
        CHECK(!memcmp(b,"abc",3) && b[3] == 0xa5);
        CHECK(r.msg_namelen == 14 && !memcmp(from,&src,5) && from[5] == 0xa5);
        CHECK(r.msg_flags == (MSG_CMSG_CLOEXEC|MSG_TRUNC|(room < 28 ? MSG_CTRUNC : 0)));
        CHECK(r.msg_controllen == (room < 16 ? 0 : room < 32 ? room : 32));
        if (room >= 16) {
            size_t n = room < 28 ? room : 28;
            CHECK(c.header.cmsg_level == SOL_SOCKET && c.header.cmsg_type == SCM_CREDENTIALS);
            CHECK(c.header.cmsg_len == n && !memcmp(c.bytes+16,&expected,n-16));
            CHECK(c.bytes[n] == 0xa5);
        } else CHECK(c.bytes[0] == 0xa5);
    }
    CHECK(connect(tx,(void *)&dst,14) == 0);
    m.msg_name = NULL;
    m.msg_namelen = 0;
    CHECK(sendmsg(tx,&m,0) == 6);
    char payload[6];
    struct iovec v = {payload,6};
    struct msghdr r = {.msg_iov=&v,.msg_iovlen=1};
    CHECK(recvmsg(rx,&r,0) == 6 && !memcmp(payload,"abcdef",6));
    CHECK(r.msg_flags == MSG_CTRUNC && r.msg_controllen == 0);
    CHECK(recvmsg(rx,&r,MSG_DONTWAIT) == -1 && errno == EAGAIN);
    puts("postmsg ok");
    return 0;
}
'''
class PostMsg(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'postmsg'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'postmsg ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/postmsg', binary, '--', '/postmsg'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        # Mutation and matching CPS change leave only the independent law.
        changes = [
            ('PostMsgHeadChecked', 'if slot == 0 goto done', 'if slot == 1 goto done',
             'eq slot z (ret slot)', 'eq slot one (ret slot)'),
            ('PostMsgHeadChecked', 'call userOk a n 1', 'call userOk hdr n 1',
             'check a n one', 'check h n one'),
            ('PostMsgHeaderChecked', 'call userOk hdr 56 1', 'call userOk hdr 56 0',
             'guard (lit 0x1) (receive', 'guard z (receive'),
            ('PostMsgStageChecked', 'if total > 4096', 'if total > 4097',
             'lt (lit 0x1000) t', 'lt (lit 0x1001) t'),
            ('PostMsgControlChecked', 'call userOk ctrl n 1', 'call userOk ctrl n 0',
             'check ctrl n one', 'check ctrl n z'),
            ('PostMsgControlChecked', 'load64 slot 16', 'load64 slot 8',
             'slot (lit 0x10) (fun (pid', 'slot (lit 0x8) (fun (pid'),
            ('PostMsgAdmissionChecked', 'if used > 32', 'if used > 33',
             'lt trunc used', 'lt (lit 0x21) used'),
            ('PostMsgPublishChecked', 'call postConsume desc opts', 'call postConsume desc 0',
             'consume d f', 'consume d z'),
            ('PostMsgPublishChecked', 'if used < 28', 'if used < 27',
             'lt used (lit 0x1c)', 'lt used (lit 0x1b)'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'PostMsg', 'PostMsgFlow', 'PostMsgLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'PostMsg.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for declaration, old, new, before, after in changes:
                with self.subTest(declaration=declaration, source=old):
                    profile.write_text(pinned)
                    code = (HERE / 'PostMsg.form').read_text()
                    self.assertEqual(code.count(old), 1)
                    (root / 'PostMsg.form').write_text(code.replace(old, new))
                    plan = (HERE / 'PostMsgFlow.form').read_text()
                    self.assertEqual(plan.count(before), 1)
                    (root / 'PostMsgFlow.form').write_text(plan.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr.decode())
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(r'(?m)^module PostMsg [0-9a-f]{64}$',
                                             'module PostMsg ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {declaration} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
