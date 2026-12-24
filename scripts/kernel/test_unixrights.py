"""Named UNIX stream SCM_RIGHTS with real file descriptions."""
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
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"line %d errno %d\n",__LINE__,errno); exit(1); } } while (0)
union control { struct cmsghdr h; char bytes[CMSG_SPACE(2*sizeof(int))]; };
static int sendfd(int s, int file, int n) {
    union control c = {0};
    struct iovec v[] = {{"x",1},{"y",1}};
    struct msghdr m = {.msg_iov=v,.msg_iovlen=2,.msg_control=&c,.msg_controllen=sizeof c};
    c.h.cmsg_level = SOL_SOCKET;
    c.h.cmsg_type = SCM_RIGHTS;
    c.h.cmsg_len = CMSG_LEN(n*sizeof(int));
    int fds[2] = {file,file};
    memcpy(CMSG_DATA(&c.h),fds,n*sizeof(int));
    return sendmsg(s,&m,MSG_NOSIGNAL);
}
static int receive(int s, int flags, int cap, int trunc, int install, const char *expect) {
    union control c = {0};
    char bytes[16] = {0};
    struct iovec v[] = {{bytes,1},{bytes+1,15}};
    struct msghdr m = {.msg_iov=v,.msg_iovlen=2,.msg_control=&c,.msg_controllen=cap};
    CHECK(recvmsg(s,&m,flags|MSG_DONTWAIT)==(int)strlen(expect));
    CHECK(!strcmp(bytes,expect));
    CHECK(m.msg_flags == ((flags & MSG_CMSG_CLOEXEC) | trunc));
    printf("%s %zu %x\n",bytes,m.msg_controllen,m.msg_flags);
    if (!install) { CHECK(!m.msg_controllen); return -1; }
    CHECK(m.msg_controllen==(cap<24?20:24));
    CHECK(c.h.cmsg_len==20 && c.h.cmsg_level==SOL_SOCKET && c.h.cmsg_type==SCM_RIGHTS);
    int fd;
    memcpy(&fd,CMSG_DATA(&c.h),sizeof fd);
    CHECK(fcntl(fd,F_GETFD)==((flags & MSG_CMSG_CLOEXEC)?FD_CLOEXEC:0));
    return fd;
}
int main(void) {
    struct sockaddr_un a = {.sun_family=AF_UNIX};
    int n = snprintf(a.sun_path+1,sizeof a.sun_path-1,"rights-%d",getpid());
    int len = offsetof(struct sockaddr_un,sun_path)+1+n;
    int server = socket(AF_UNIX,SOCK_STREAM,0), client = socket(AF_UNIX,SOCK_STREAM,0);
    CHECK(!bind(server,(void*)&a,len) && !listen(server,2));
    CHECK(!connect(client,(void*)&a,len));
    int file = memfd_create("rights",MFD_CLOEXEC);
    CHECK(write(file,"abc",3)==3 && lseek(file,0,SEEK_SET)==0);
    CHECK(sendfd(client,-1,1)==-1 && errno==EBADF);
    CHECK(write(client,"p",1)==1 && sendfd(client,file,1)==2);
    CHECK(!close(file) && write(client,"z",1)==1);
    int peer = accept(server,NULL,NULL);
    CHECK(peer>=0 && !close(server));
    int peek = receive(peer,MSG_PEEK|MSG_CMSG_CLOEXEC,24,0,1,"pxy");
    char ch;
    CHECK(read(peek,&ch,1)==1 && ch=='a');
    int real = receive(peer,0,24,0,1,"pxy");
    CHECK(real!=peek && !close(peek) && read(real,&ch,1)==1 && ch=='b');
    receive(peer,0,24,0,0,"z");
    CHECK(sendfd(peer,real,2)==2);
    int single = receive(client,MSG_CMSG_CLOEXEC,20,MSG_CTRUNC,1,"xy");
    CHECK(read(single,&ch,1)==1 && ch=='c' && !close(single));
    CHECK(sendfd(peer,real,1)==2);
    receive(client,0,0,MSG_CTRUNC,0,"xy");
    CHECK(sendfd(peer,real,1)==2 && read(client,&ch,1)==1 && ch=='x');
    receive(client,0,24,0,0,"y");
    CHECK(sendfd(peer,real,1)==2 && !close(real) && !close(peer));
    int last = receive(client,0,24,0,1,"xy");
    CHECK(lseek(last,0,SEEK_CUR)==3 && !close(last) && !close(client));
}
'''


class UnixRights(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'unixrights'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/unixrights', binary, '--', '/unixrights'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Flow', 'NamedLaw',
                         'StreamFlow', 'UplinkLaw', 'UnixRightsLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            frame = root / 'frame'
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Flow.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for decl, old, new, term, replacement in (
                ('UnixGateChecked', 'x = load64 s 176\nif x != 0 goto unix',
                 'x = load64 s 184\nif x != 0 goto unix',
                 'read64 s (lit 0xb0) (fun (family', 'read64 s (lit 0xb8) (fun (family'),
                ('UnixReleaseChecked', 'peer = peer - 2048', 'peer = peer - 2040',
                 'drop (sat ring (lit 0x800))', 'drop (sat ring (lit 0x7f8))'),
                ('UnixCommitChecked', 'if rc == 0 goto done\nif held',
                 'if rc == 1 goto done\nif held', 'eq rc z done (eq held',
                 'eq rc (lit 0x1) done (eq held'),
                ('UnixCommitChecked', 'requested = skip + rc', 'requested = skip + requested',
                 'hold box held skip (plus skip rc)', 'hold box held skip (plus skip total)'),
                ('UnixMasksChecked', 'mask = 0x40004142', 'mask = 0xc0004142',
                 'lookup frame z (lit 0x40004142)', 'lookup frame z (lit 0xc0004142)'),
                ('UnixStampChecked', 'call scStamp peer q pos n', 'call scStamp q peer pos n',
                 'stamp sender queue pos n', 'stamp queue sender pos n'),
                ('UnixStampChecked', 'if rc != 0 goto tagError', 'if rc != 1 goto tagError',
                 'eq result z (move ptr', 'eq result (lit 0x1) (move ptr'),
                ('UnixStampChecked', 'tagError:\nreturn rc', 'tagError:\nreturn n',
                 'publish) (ret result)', 'publish) (ret n)'),
                ('UnixDeliveryChecked', 'call scDeliver s ctrl size flags rc hdr',
                 'call scDeliver s ctrl size flags total hdr', 'receive s ctrl room opts rc hdr',
                 'receive s ctrl room opts total hdr'),
                ('UnixDeliveryChecked', 'if rc == 0 goto empty\ncall scDeliver',
                 'if rc == 1 goto empty\ncall scDeliver', 'eq rc z empty deliver',
                 'eq rc (lit 0x1) empty deliver'),
                ('UnixWindowChecked', 'if size <= 1064 goto prefix\nsize = 1064',
                 'if size <= 1072 goto prefix\nsize = 1072', 'window (lit 0x428)',
                 'window (lit 0x430)'),
                ('UnixWindowChecked', 'if size < 16 goto ready', 'if size < 20 goto ready',
                 'window (lit 0x428) (lit 0x10)', 'window (lit 0x428) (lit 0x14)'),
                ('ArchFlow_flowTransfer', 'call scLimit q n used', 'call scLimit q n n', '', ''),
                ('ArchFlow_flowRing', 'call kAlloc 67664', 'call kAlloc 67648', '', ''),
                ('ArchFlow_flowUnix_ready', 'flags = flags & 0x40000002',
                 'flags = flags & 0x40000000', '', ''),
                ('ArchFlow_flowTransfer_copy', 'call msgAdvance ptr n msg',
                 'call msgAdvance ptr n 0', '', ''),
                ('ArchFlow_flowRing', 'store64 ring 0 64', 'store64 ring 0 56', '', ''),
            ):
                with self.subTest(decl=decl, mutation=new):
                    source = (HERE / 'Flow.form').read_text()
                    self.assertEqual(source.count(old), 1)
                    (root / 'Flow.form').write_text(source.replace(old, new))
                    plan = (HERE / 'StreamFlow.form').read_text()
                    if term:
                        self.assertEqual(plan.count(term), 1)
                        plan = plan.replace(term, replacement)
                    (root / 'StreamFlow.form').write_text(plan)
                    profile.write_bytes(pinned)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Flow [0-9a-f]{64}$',
                                             b'module Flow ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
