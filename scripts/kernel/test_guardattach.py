"""Filter guards in a disposable child, independent of host initial mode."""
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
#include <errno.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stdio.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERR(x,e) ((x)==-1 && errno==(e))
#define SEC(o,f,p) syscall(SYS_seccomp,o,f,p)
#define MODE prctl(PR_GET_SECCOMP,0L,0L,0L,0L)
static int child(int guest) {
    unsigned actions[]={0,0x80000000,0x50000,0x7fff0000}, unknown=0x12340000;
    struct sock_filter rules[]={
        BPF_STMT(BPF_LD|BPF_W|BPF_ABS,0),
        BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K,SYS_getppid,0,1),
        BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_ERRNO|EACCES),
        BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_ALLOW),
    };
    struct sock_fprog p={4,rules};
    if (!guest && (syscall(SYS_getppid)<0 || SEC(2,0,actions)<0)) return 200;
    if (guest) {
        CHECK(MODE==0);
        CHECK(ERR(SEC(1,0,&p),EACCES));
    }
    CHECK(prctl(PR_SET_NO_NEW_PRIVS,1L,0L,0L,0L)==0);
    if (guest) {
        CHECK(ERR(SEC(1,1,&p),EINVAL));
        CHECK(ERR(SEC(0,0,0),EINVAL));
        unsigned trace=0x7ff00000;
        CHECK(ERR(SEC(2,0,&trace),EOPNOTSUPP));
    }
    for (int i=0;i<4;i++) CHECK(SEC(2,0,actions+i)==0);
    CHECK(ERR(SEC(2,0,&unknown),EOPNOTSUPP));
    CHECK(ERR(SEC(2,1,actions),EINVAL));
    CHECK(ERR(SEC(2,0,(void*)-1),EFAULT));
    CHECK(ERR(SEC(1,0,(void*)-1),EFAULT));
    p.len=0; CHECK(ERR(SEC(1,0,&p),EINVAL));
    p.len=4097; CHECK(ERR(SEC(1,0,&p),EINVAL));
    p.len=4; p.filter=(void*)-1; CHECK(ERR(SEC(1,0,&p),EFAULT));
    p.filter=rules; rules[3].code=0xffff;
    CHECK(ERR(SEC(1,0,&p),EINVAL));
    CHECK(syscall(SYS_getppid)>=0);
    if (guest) CHECK(MODE==0);
    rules[3].code=BPF_RET|BPF_K;
    CHECK(SEC(1,0,&p)==0);
    rules[2].k=SECCOMP_RET_ALLOW;
    CHECK(ERR(syscall(SYS_getppid),EACCES));
    CHECK(MODE==2);
    CHECK(prctl(PR_SET_SECCOMP,2L,&p,0L,0L)==0);
    CHECK(ERR(syscall(SYS_getppid),EACCES));
    return 0;
}
int main(int argc,char **argv) {
    pid_t pid=fork();
    if (!pid) _exit(child(argc==2));
    int status;
    CHECK(pid>0 && waitpid(pid,&status,0)==pid && WIFEXITED(status));
    if (WEXITSTATUS(status)) return WEXITSTATUS(status);
    puts("filter snapshot, refusal and stacking ok");
    return 0;
}
'''


class GuardAttach(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'guardattach'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        if result.returncode == 200:
            self.skipTest("host policy prevents native comparison")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(result.stdout)
        return binary, result.stdout

    def test_native(self):
        self.oracle()

    def test_guest(self):
        import test_machine
        binary, expected = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf('/guardattach', binary)
                self.assertEqual(app.launch('/guardattach', 'guest'),
                                 test_machine.FormKernel.banner.decode() + expected.decode())

    def test_repinned(self):
        for name in ('Architecture', 'GuardAttach', 'GuardAttachLaw', 'GuardAttachFlow', 'Words', 'Frame'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        impl = self.cwd / 'GuardAttach.form'
        flow = self.cwd / 'GuardAttachFlow.form'
        old, code, plan = profile.read_bytes(), impl.read_bytes(), flow.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', impl.name, frame], cwd=self.cwd,
                                  capture_output=True, timeout=45)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('ArchFlow_guardCall', b'frame Frame_rdi', b'frame Frame_rsi', None),
            ('GuardReserveChecked', b'kAlloc 1048576', b'kAlloc 524288',
             (b'alloc (lit 0x100000)', b'alloc (lit 0x80000)')),
            ('GuardAdminChecked', b'userOk arg 4 0', b'userOk arg 2 0',
             (b'probe arg (lit 0x4)', b'probe arg (lit 0x2)')),
            ('GuardAdminChecked', b'flags & 0xffffffff', b'flags & 0',
             (b'band flags mask', b'band flags z')),
            ('GuardInstallChecked', b'userOk arg 16 0', b'userOk arg 8 0',
             (b'probe arg (lit 0x10)', b'probe arg (lit 0x8)')),
            ('GuardInstallChecked', b'n >= 4097', b'n >= 4098',
             (b'lt n (lit 0x1001)', b'lt n (lit 0x1002)')),
            ('GuardInstallChecked', b'x = prev & 1', b'x = prev & 2',
             (b'band tag (lit 0x1)', b'band tag (lit 0x2)')),
            ('GuardInstallChecked', b'userOk src x 0', b'userOk src n 0',
             (b'probe src (mul n word)', b'probe src n')),
            ('GuardInstallChecked', b'charge = charge + 4', b'charge = charge + 3',
             (b'plus (plus n old) (lit 0x4)', b'plus (plus n old) (lit 0x3)')),
            ('GuardPublishChecked', b'charge >= 32769', b'charge >= 32770',
             (b'lt charge (lit 0x8001)', b'lt charge (lit 0x8002)')),
            ('GuardPublishChecked', b'next >= 1048577', b'next >= 1048578',
             (b'lt next (lit 0x100001)', b'lt next (lit 0x100002)')),
            ('GuardPublishChecked', b'guardValid code n', b'guardValid src n',
             (b'valid code n', b'valid src n')),
            ('GuardPublishChecked', b'x != 1 goto invalid', b'x != 0 goto invalid',
             (b'eq ok one', b'eq ok z')),
            ('GuardModesChecked', b'x = x | 2', b'x = x | 1',
             (b'bor mode (lit 0x2)', b'bor mode (lit 0x1)')),
            ('GuardPublishChecked', b'store64 code x 24', b'store64 code x 16',
             (b'store arena header', b'store arena (lit 0x10)')),
            ('GuardPublishChecked', b'store64 node charge 16', b'store64 node n 16',
             (b'store node (lit 0x10) charge', b'store node (lit 0x10) n')),
            ('GuardPublishChecked',
             b'store64 p next 8\nx = node | 1\nstore64 t x 496',
             b'x = node | 1\nstore64 t x 496\nstore64 p next 8',
             (b'store pool word next (store t (lit 0x1f0) (bor node one)',
              b'store t (lit 0x1f0) (bor node one) (store pool word next')),
        ]
        for name, before, after, pair in cases:
            with self.subTest(name=name, mutation=after):
                self.assertEqual(code.count(before), 1)
                impl.write_bytes(code.replace(before, after))
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                flow.write_bytes(plan.replace(*pair, 1) if pair else plan)
                profile.write_bytes(old)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module GuardAttach [0-9a-f]{64}$',
                                         b'module GuardAttach ' + digest[1], old)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {name} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
