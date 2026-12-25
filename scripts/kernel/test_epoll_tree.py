"""One-hop x86-64 epoll differential with explicit guest-only limits."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("failed line %d\n", __LINE__); return 1; } } while (0)
#define ERR(x,e) CHECK((x)==-1 && errno==(e))
#define ADD EPOLL_CTL_ADD
#define MOD EPOLL_CTL_MOD
#define DEL EPOLL_CTL_DEL
#define IN EPOLLIN
#define EDGE (IN | EPOLLET)
#define ONCE (IN | EPOLLONESHOT)
#define TAG 0x12345678abcdef00ULL
static int ctl(int ep,int op,int fd,unsigned mask,unsigned long long tag) {
    struct epoll_event ev = {.events=mask,.data.u64=tag};
    return epoll_ctl(ep,op,fd,&ev);
}
static int ready(int ep,int n) {
    struct pollfd p = {.fd=ep,.events=POLLIN};
    return poll(&p,1,0)==n && p.revents==(n ? POLLIN : 0);
}
// Zero means no delivery. Check for unexpected extra events as well.
static int expect(int ep,unsigned long long tag) {
    struct epoll_event out[2] = {0};
    int n=epoll_wait(ep,out,2,0);
    return tag ? n==1 && out[0].events==IN && out[0].data.u64==tag : n==0;
}
int main(int argc,char **argv) {
    int guest=argc==2 && argv[1][0]=='G';
    int a=epoll_create1(0), b=epoll_create1(0), c=epoll_create1(0);
    int fd=eventfd(0,EFD_NONBLOCK), alias=dup(b), parent=dup(a);
    CHECK(a>=0 && b>=0 && c>=0 && fd>=0 && alias>=0 && parent>=0);
    ERR(ctl(a,ADD,a,IN,1),EINVAL);
    ERR(ctl(a,ADD,parent,IN,1),EINVAL);
    CHECK(!ctl(b,ADD,fd,EDGE,11));
    if (guest) {
        ERR(ctl(a,ADD,b,EDGE,2),EINVAL);
        ERR(ctl(a,DEL,b,0,0),ENOENT);
    }
    CHECK(!ctl(a,ADD,b,IN,TAG));
    ERR(ctl(parent,ADD,b,IN,3),EEXIST);
    ERR(ctl(alias,ADD,parent,IN,4),ELOOP);
    if (guest) {
        ERR(ctl(parent,MOD,b,EDGE,5),EINVAL);
        // Extend a -> b in either direction via aliases.
        ERR(ctl(c,ADD,parent,IN,6),ELOOP);
        ERR(ctl(alias,ADD,c,IN,7),ELOOP);
        ERR(ctl(c,DEL,parent,0,0),ENOENT);
        ERR(ctl(alias,DEL,c,0,0),ENOENT);
    }
    CHECK(ready(a,0) && expect(a,0));
    for (int i=0;i<2;i++) {
        eventfd_t value;
        CHECK(!eventfd_write(fd,1));
        CHECK(ready(parent,1) && expect(a,TAG) && expect(parent,TAG));
        CHECK(expect(alias,11) && expect(b,0));
        CHECK(ready(a,0) && expect(a,0));
        // Drain before generating another edge. No stale queue assumptions.
        CHECK(!eventfd_read(fd,&value) && value==1);
    }
    puts("peek edge");
    CHECK(!ctl(b,MOD,fd,IN,12));
    CHECK(!eventfd_write(fd,1));
    CHECK(expect(a,TAG) && expect(b,12) && expect(b,12) && expect(a,TAG));
    CHECK(!ctl(parent,MOD,b,ONCE,21));
    CHECK(expect(a,21) && ready(a,0) && expect(parent,0));
    ERR(ctl(b,ADD,a,IN,22),ELOOP);
    CHECK(expect(a,0) && expect(b,12));
    CHECK(!ctl(a,MOD,b,ONCE,23));
    CHECK(ready(a,1) && expect(a,23) && expect(a,0));
    CHECK(!ctl(a,DEL,b,0,0));
    ERR(ctl(a,DEL,b,0,0),ENOENT);
    ERR(ctl(a,MOD,b,IN,24),ENOENT);
    CHECK(expect(a,0) && expect(b,12));
    puts("level rearm delete");
    CHECK(!ctl(a,ADD,b,IN,31));
    CHECK(!close(a) && !close(b));
    CHECK(expect(parent,31) && expect(alias,12));
    // Reuse the registered number for a different, independently ready epoll.
    CHECK(dup2(c,b)==b && !ctl(c,ADD,fd,IN,32));
    ERR(ctl(parent,DEL,b,0,0),ENOENT);
    CHECK(expect(parent,31));
    CHECK(!close(alias));
    CHECK(ready(parent,0) && expect(parent,0) && expect(b,32));
    CHECK(!ctl(parent,ADD,b,IN,33) && expect(parent,33));
    CHECK(!close(fd) && ready(parent,0) && expect(parent,0) && expect(c,0));
    CHECK(!close(parent));
    CHECK(dup2(b,a)==a && expect(a,0));
    puts("reuse cleanup");
    if (guest) puts("one-hop limits");
    return 0;
}
'''


class EpollTree(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'epoll-tree'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=tmp.name,
                       env=dict(os.environ, TMPDIR=tmp.name), input=PROBE.encode(),
                       check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'peek edge\nlevel rearm delete\nreuse cleanup\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected

    def test_repinned_guards(self):
        # Change both code and plan. The independent law, not a stale digest
        # or mismatched reflection, must reject each corrupted module.
        cases = (
            ('EventFlow', b'EpLinkChecked', 'if q == p goto invalid', 'if q == d goto invalid',
             'eq q p invalid', 'eq q desc invalid'),
            ('EventFlow', b'EpLinkChecked', 'r = call evNest p q', 'r = call evNest q p',
             'nest p q', 'nest q p'),
            ('EventFlow', b'EpLinkChecked', 'if r != 1 goto deep', 'if r != 0 goto deep',
             'eq ok (lit 0x1) ordinary', 'eq ok (lit 0x0) ordinary'),
            ('NestLaw', b'NestChecked', 'if r == q goto reject', 'if r == p goto reject',
             'eq r q reject', 'eq r p reject'),
            ('NestLaw', b'NestChecked', 'if t == p goto reject', 'if t == q goto reject',
             'eq t p reject', 'eq t q reject'),
            ('LeafLaw', b'LeafEntryChecked', 'if r == 8 goto nested', 'if r == 9 goto nested',
             'eq kind (lit 0x8)\n    (read64 desc', 'eq kind (lit 0x9)\n    (read64 desc'),
            ('LeafLaw', b'LeafStepChecked', 'if r == 8 goto next', 'if r == 9 goto next',
             'eq kind (lit 0x8) absent', 'eq kind (lit 0x9) absent'),
            ('LeafLaw', b'LeafStepChecked', 'if mask == 0 goto next', 'if mask == 0 goto deliver',
             'eq mask z absent', 'eq mask z (ret (lit 0x1))'),
            ('LeafLaw', b'LeafStepChecked', 'r = bits & 0x2019', 'r = bits & 0x2018',
             'band bits (lit 0x2019)) z writable', 'band bits (lit 0x2018)) z writable'),
        )
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self.cwd = Path(tmp)
            self.healthy_outputs = {}
            for flow, law, before, after, plan, changed in cases:
                module = 'Event' if flow == 'EventFlow' else 'EventTree'
                with self.subTest(law=law, change=after):
                    baseline = self._valid_frame(module)
                    for name, old, new in [(module, before, after), (flow, plan, changed)]:
                        path = self.cwd / (name + '.form')
                        text = path.read_text()
                        self.assertEqual(text.count(old), 1)
                        path.write_text(text.replace(old, new))
                    self._assert_repinned_rejected(baseline, law)

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/epoll-tree', binary, '--', '/epoll-tree', 'G'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'one-hop limits\n\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
