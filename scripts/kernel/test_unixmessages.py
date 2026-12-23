"""UNIX socketpair ABI, control ownership, and matched bad-plan regressions."""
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
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failure %d %d\n", __LINE__, errno); return 1; } } while (0)
static int file(void) { return syscall(SYS_memfd_create, "rights", 1); }
static int exercise(int style, const char *path) {
    int pair[2];
    CHECK(socketpair(AF_UNIX, style | SOCK_NONBLOCK, 0, pair) == 0);
    int a = pair[0], b = pair[1];
    char buf[8] = {0};
    struct iovec src[] = {{"a",1},{NULL,0},{"bc",2}};
    struct iovec dst[] = {{buf,2},{buf+2,1}};
    union { struct cmsghdr h; unsigned char raw[32]; } c, out;
    memset(&c, 0, sizeof c);
    struct msghdr tx = {.msg_iov=src, .msg_iovlen=3,
                        .msg_control=c.raw, .msg_controllen=CMSG_SPACE(sizeof(int))};
    struct msghdr rx = {.msg_iov=dst, .msg_iovlen=2,
                        .msg_control=out.raw, .msg_controllen=sizeof out};
    struct cmsghdr *h = CMSG_FIRSTHDR(&tx);
    h->cmsg_level = SOL_SOCKET;
    h->cmsg_type = SCM_RIGHTS;
    h->cmsg_len = CMSG_LEN(sizeof(int));
    int *ids = (int *)CMSG_DATA(h);
    ids[0] = -1;
    CHECK(sendmsg(a, &tx, 0) == -1 && errno == EBADF);
    h->cmsg_len = 15;
    CHECK(sendmsg(a, &tx, 0) == -1 && errno == EINVAL);
    h->cmsg_len = 25;
    CHECK(sendmsg(a, &tx, 0) == -1 && errno == EINVAL);
    h->cmsg_len = CMSG_LEN(sizeof(int));
    CHECK(recvmsg(b, &rx, 0) == -1 && errno == EAGAIN);
    int fd = file();
    CHECK(fd >= 0 && write(fd,"xy",2)==2 && lseek(fd,0,SEEK_SET)==0);
    ids[0] = fd;
    struct msghdr bad = tx;
    bad.msg_iov = (void *)1;
    CHECK(sendmsg(a,&bad,0)==-1 && errno==EFAULT);
    bad.msg_iovlen = 1025;
    CHECK(sendmsg(a,&bad,0)==-1 && errno==EMSGSIZE);
    bad = tx;
    bad.msg_control = (void *)1;
    CHECK(sendmsg(a,&bad,0)==-1 && errno==EFAULT);
    struct iovec invalid = {(void *)1,1};
    bad = tx;
    bad.msg_iov = &invalid;
    bad.msg_iovlen = 1;
    CHECK(sendmsg(a,&bad,0)==-1 && errno==EFAULT);
    CHECK(recvmsg(b,&rx,0)==-1 && errno==EAGAIN);
    CHECK(sendmsg(a, &tx, MSG_NOSIGNAL) == 3);
    CHECK(close(fd) == 0);
    int reused = file();
    CHECK(reused == fd);
    rx.msg_iovlen = 1;
    dst[0].iov_len = 3;
    CHECK(recvmsg(b,&rx,MSG_PEEK|MSG_CMSG_CLOEXEC)==3);
    CHECK(rx.msg_flags == MSG_CMSG_CLOEXEC && rx.msg_controllen == 24);
    CHECK(out.h.cmsg_level == SOL_SOCKET && out.h.cmsg_type == SCM_RIGHTS && out.h.cmsg_len == 20);
    int first = *(int *)CMSG_DATA(&out.h);
    CHECK(fcntl(first,F_GETFD) == FD_CLOEXEC);
    char byte;
    CHECK(read(first,&byte,1)==1 && byte=='x');
    rx.msg_iovlen = 2;
    dst[0].iov_len = 2;
    memset(buf,0,sizeof buf);
    CHECK(recvmsg(b,&rx,0)==3 && !memcmp(buf,"abc",3));
    int second = *(int *)CMSG_DATA(&out.h);
    CHECK(second != first && fcntl(second,F_GETFD)==0);
    CHECK(read(second,&byte,1)==1 && byte=='y');
    CHECK(rx.msg_flags==0 && rx.msg_controllen==24);
    CHECK(close(first)==0 && close(second)==0);
    ids[0] = ids[1] = reused;
    h->cmsg_len = CMSG_LEN(2*sizeof(int));
    for (int space=0; space<=24; ++space) {
        CHECK(sendmsg(a,&tx,0)==3);
        memset(&out,0x5a,sizeof out);
        rx.msg_controllen = space;
        CHECK(recvmsg(b,&rx,0)==3);
        int got = space<20 ? 0 : space<24 ? 1 : 2;
        CHECK(rx.msg_flags==(got==2 ? 0 : MSG_CTRUNC));
        CHECK(rx.msg_controllen==(got ? space : 0));
        CHECK(out.raw[space]==0x5a);
        if (got) CHECK(out.h.cmsg_len==CMSG_LEN(got*sizeof(int)));
        for (int i=0; i<got; i++) CHECK(close(((int *)CMSG_DATA(&out.h))[i])==0);
    }
    if (style==SOCK_SEQPACKET) {
        CHECK(sendmsg(a,&tx,0)==3);
        rx.msg_iovlen=1;
        rx.msg_controllen=0;
        CHECK(recvmsg(b,&rx,MSG_TRUNC)==3);
        CHECK(rx.msg_flags==(MSG_TRUNC|MSG_CTRUNC));
        tx.msg_iovlen=0;
        CHECK(sendmsg(a,&tx,0)==0);
        CHECK(recvmsg(b,&rx,0)==0 && rx.msg_flags==MSG_CTRUNC);
        tx.msg_iovlen=3;
    } else {
        CHECK(write(a,"!",1)==1 && sendmsg(a,&tx,0)==3 && write(a,"?",1)==1);
        CHECK(read(b,buf,1)==1 && buf[0]=='!');
        rx.msg_controllen=0;
        dst[0].iov_len=8;
        rx.msg_iovlen=1;
        CHECK(recvmsg(b,&rx,0)==3 && rx.msg_flags==MSG_CTRUNC);
        CHECK(read(b,buf,1)==1 && buf[0]=='?');
    }
    union { struct cmsghdr h; unsigned char raw[CMSG_SPACE(254*sizeof(int))]; } many;
    memset(&many,0,sizeof many);
    tx.msg_control=many.raw;
    tx.msg_controllen=sizeof many;
    many.h.cmsg_level=SOL_SOCKET;
    many.h.cmsg_type=SCM_RIGHTS;
    for (int i=0; i<254; ++i) ((int *)CMSG_DATA(&many.h))[i]=reused;
    many.h.cmsg_len=CMSG_LEN(254*sizeof(int));
    CHECK(sendmsg(a,&tx,0)==-1 && errno==EINVAL);
    many.h.cmsg_len=CMSG_LEN(253*sizeof(int));
    CHECK(sendmsg(a,&tx,0)==3);
    rx.msg_controllen=0;
    CHECK(recvmsg(b,&rx,0)>0 && (rx.msg_flags&MSG_CTRUNC));
    tx.msg_control=c.raw;
    tx.msg_controllen=sizeof(struct cmsghdr)+2*sizeof(int);
    CHECK(close(reused)==0);
    // Plain reads must discard both queued aliases, or fdStore fills up.
    for (int i=0; i<260; ++i) {
        ids[0] = ids[1] = open(path,O_RDONLY);
        CHECK(ids[0]>=0 && sendmsg(a,&tx,0)==3 && close(ids[0])==0);
        CHECK(read(b,buf,sizeof buf)==3);
    }
    CHECK(close(a)==0 && close(b)==0);
    // Closing a socket with unread rights must also release every hold.
    for (int i=0; i<260; ++i) {
        CHECK(socketpair(AF_UNIX,style,0,pair)==0);
        ids[0] = ids[1] = open(path,O_RDONLY);
        CHECK(ids[0]>=0 && sendmsg(pair[0],&tx,0)==3 && close(ids[0])==0);
        CHECK(close(pair[1])==0 && close(pair[0])==0);
    }
    printf("%d rights ok\n",style);
    return 0;
}
int main(int argc, char **argv) {
    CHECK(exercise(SOCK_STREAM,argv[0])==0 && exercise(SOCK_SEQPACKET,argv[0])==0);
    return 0;
}
'''


class UnixMessages(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'unixmessages'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout), (0, b'1 rights ok\n5 rights ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/unixmessages', binary, '--', '/unixmessages'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        # A paired change bypasses plain plan equality but not the independent law.
        changes = [
            ('ArchFlow_localClose', 'call msgDrop box\nstore64 p', 'call msgDrop p\nstore64 p'),
            ('ArchFlow_localTransfer_check', 'call msgAdvance p n opts', 'call msgAdvance p 0 opts'),
            ('ArchFlow_localPacket_walk', 'call msgAdvance p span opts', 'call msgAdvance p len opts'),
            ('ArchFlow_msgParse', 'if len > size goto invalid', 'if len > 1032 goto invalid'),
            ('ArchFlow_msgVec', 'if slots > 1024', 'if slots > 1025'),
            ('ArchFlow_msgRecv', 'call userOk control size 1', 'call userOk control size 0'),
            ('ArchFlow_msgCall_validate', 'call userOk hdr 56 1', 'call userOk hdr 48 1'),
            ('ArchFlow_msgDrop_release', 'refs = refs - 1', 'refs = refs - 2'),
            ('MessageAdmission', 'if count > 253 goto invalid', 'if count > 254 goto invalid',
             'lt (lit 0xfd) count\n', 'lt (lit 0xfe) count\n'),
            ('MessageAdmission', 'if ok != 0 goto busy', 'if ok != 1 goto busy',
             'eq ok20 (lit 0x0)', 'eq ok20 (lit 0x1)'),
            ('MessageRegular', 'if mode != 0x8000', 'if mode != 0x4000',
             'mode6 (lit 0xf000)) (lit 0x8000)', 'mode6 (lit 0xf000)) (lit 0x4000)'),
            ('MessageInstall', 'if room < 4', 'if room < 3',
             'lt room (lit 0x4)', 'lt room (lit 0x3)'),
            ('MessageInstall', 'if num >= 256', 'if num >= 257',
             'lt num1 (lit 0x100)', 'lt num1 (lit 0x101)'),
            ('MessageInstall', 'store64 slot clo 8', 'store64 slot 0 8',
             'write64 slot3 (lit 0x8) clo', 'write64 slot3 (lit 0x8) (lit 0x0)'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Local', 'ChannelFlow', 'LocalFlow', 'MessageFlow',
                         'MessageLaw', 'MultiMsg', 'MultiMsgFlow', 'MultiMsgLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check(unit):
                return subprocess.run([FORM, '--proof-frame', unit + '.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            active = None
            for declaration, old, new, *paired in changes:
                unit = 'Local' if declaration.startswith('ArchFlow_local') else 'MultiMsg'
                filename = unit + '.form'
                if unit != active:
                    profile.write_text(pinned)
                    for source in (filename, 'MessageFlow.form'):
                        shutil.copyfile(HERE / source, root / source)
                    valid = check(unit)
                    self.assertEqual(valid.returncode, 0, valid.stderr)
                    original = frame.read_bytes()
                    self.assertTrue(original)
                    active = unit
                with self.subTest(declaration=declaration, source=old):
                    profile.write_text(pinned)
                    code = (HERE / filename).read_text()
                    self.assertEqual(code.count(old), 1)
                    (root / filename).write_text(code.replace(old, new))
                    plan = (HERE / 'MessageFlow.form').read_text()
                    if paired:
                        self.assertEqual(plan.count(paired[0]), 1)
                        plan = plan.replace(*paired)
                    (root / 'MessageFlow.form').write_text(plan)
                    stale = check(unit)
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr.decode())
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(r'(?m)^module ' + unit + r' [0-9a-f]{64}$',
                                             'module ' + unit + ' ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check(unit)
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {declaration} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
