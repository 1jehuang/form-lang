"""Security prctls in a disposable child. Guest bounding set is empty."""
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
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
static long ctl(long op,long b,long c,long d,long e) {
    long r=syscall(SYS_prctl,op,b,c,d,e);
    return r<0 ? -errno : r;
}
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define GET ctl(39,0,0,0,0)
#define SET ctl(38,1,0,0,0)
static int waited(pid_t child) {
    int status;
    return child>0 && waitpid(child,&status,0)==child && WIFEXITED(status) && !WEXITSTATUS(status);
}
int main(int argc,char **argv) {
    if(argc==2) return GET==1 ? 0 : 1;
    long high=1L<<32;
    long initial=GET;
    CHECK(initial==0 || (strcmp(argv[0],"/procfrontend") && initial==1));
    for(long cap=0;cap<=40;cap++) {
        long bit=ctl(23,cap,0,0,0);
        // Native Linux may retain a nonempty bounding set.
        CHECK(bit==0 || (strcmp(argv[0],"/procfrontend") && bit==1));
        CHECK(ctl(23,cap,1,2,3)==bit);
        CHECK(ctl(47,1,cap,0,0)==0);
    }
    CHECK(ctl(23,41,0,0,0)==-EINVAL && ctl(23,high,0,0,0)==-EINVAL);
    CHECK(ctl(47,1,41,0,0)==-EINVAL && ctl(47,1,high,0,0)==-EINVAL);
    CHECK(ctl(47,1,0,1,0)==-EINVAL && ctl(47,1,0,0,1)==-EINVAL);
    CHECK(ctl(47,5,0,0,0)==-EINVAL);
    for(long op=38;op<=39;op++) {
        long b=39-op;
        CHECK(ctl(op,b+high,0,0,0)==-EINVAL);
        CHECK(ctl(op,b,high,0,0)==-EINVAL);
        CHECK(ctl(op,b,0,high,0)==-EINVAL);
        CHECK(ctl(op,b,0,0,high)==-EINVAL);
    }
    CHECK(GET==initial);
    pid_t child=fork();
    if(!child) {
        CHECK(GET==initial && SET==0 && GET==1 && SET==0);
        CHECK(ctl(38,0,0,0,0)==-EINVAL && GET==1);
        pid_t next=fork();
        if(!next) {
            CHECK(GET==1);
            execl(argv[0],argv[0],"check",(char *)0);
            return 1;
        }
        CHECK(waited(next) && GET==1);
        return 0;
    }
    CHECK(waited(child) && GET==initial);
    puts("prctl guards and fork/exec inheritance ok");
    return 0;
}
'''


class ProcFrontend(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'procfrontend'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(result.stdout)
        return binary, result.stdout

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, expected = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/procfrontend', binary, '--', '/procfrontend'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + expected +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        impl = self.cwd / 'Identity.form'
        flow = self.cwd / 'IdentityFlow.form'
        old, code, plan = profile.read_bytes(), impl.read_bytes(), flow.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', impl.name, frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('ArchFlow_identityCall', b'p = load64 frame Frame_r10', b'p = load64 frame Frame_r8', None),
            ('ArchFlow_identitySecurity', b'load64 t 496\nresult = result &', b'load64 t 488\nresult = result &', None),
            ('identitySecuritySafe', b'result = result | 1', b'result = 1',
             (b'(bor x one) (ret z)', b'one (ret z)')),
            ('identitySecuritySafe', b'result = result & 1', b'result = result & 3',
             (b'ret (band x one)', b'ret (band x (lit 0x3))')),
            ('identitySecuritySafe', b'if result > 1 goto filtered', b'if result > 0 goto filtered',
             (b'lt one x (ret (lit 0x2))', b'lt z x (ret (lit 0x2))')),
            ('identitySecuritySafe', b'if b != 2 goto invalid', b'if b != 1 goto invalid',
             (b'eq b (lit 0x2) (admin', b'eq b one (admin')),
            ('identitySecuritySafe', b'call guardAdmin 1 0 c', b'call guardAdmin 1 0 d',
             (b'admin one z c ret', b'admin one z d ret')),
            ('identitySecuritySafe', b'if e != 0 goto invalid', b'if d != 0 goto invalid',
             (b'eq e z checked invalid) invalid)', b'eq d z checked invalid) invalid)')),
            ('identitySecuritySafe', b'if c > 40 goto invalid', b'if c > 41 goto invalid',
             (b'eq b one (cap c) invalid;', b'eq b one (lt (lit 0x29) c invalid (ret z)) invalid;')),
        ]
        for name, before, after, pair in cases:
            with self.subTest(name=name, mutation=after):
                self.assertEqual(code.count(before), 1)
                impl.write_bytes(code.replace(before, after))
                if pair:
                    self.assertEqual(plan.split(b"# Security confinement")[0].count(pair[0]), 1)
                flow.write_bytes(plan.replace(*pair, 1) if pair else plan)
                profile.write_bytes(old)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Identity [0-9a-f]{64}$',
                                         b'module Identity ' + digest[1], old)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {name} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
