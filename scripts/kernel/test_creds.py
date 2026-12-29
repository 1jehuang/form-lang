"""Credential ABI. Only the disposable child invokes setters."""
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
#include <linux/capability.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <stdint.h>

static int failed;
static void check(int line, long want, long nr, long a, long b, long c) {
    errno = 0;
    long rc = syscall(nr,a,b,c,0L,0L,0L);
    long got = rc == -1 ? -errno : rc;
    if (got != want) {
        fprintf(stderr,"line %d syscall %ld got %ld want %ld\n",line,nr,got,want);
        failed = 1;
    }
    printf("%ld %ld\n",nr,got == want && got > 0 ? 1 : got);
}
#define C(w,n,a,b,c) check(__LINE__,w,n,(long)(a),(long)(b),(long)(c))
#define VERIFY(x) do { if (!(x)) return __LINE__; } while (0)
int main(void) {
    struct __user_cap_header_struct h = {_LINUX_CAPABILITY_VERSION_3,0};
    uint32_t bits[7] = {0};
    long u = getuid(), g = getgid();
    if (!u || !g || syscall(SYS_capget,&h,bits) || bits[0] || bits[1] || bits[3] || bits[4]) return 77;
    // Clear inherited-only host bits in this disposable child.
    bits[2] = bits[5] = 0;
    C(0,SYS_capset,&h,bits,0);
    C(0,SYS_prctl,7,0,0);
    C(0,SYS_prctl,27,0,0);
    for (int i=0; i<2; ++i) {
        long own=i?g:u, r=own | (1L<<32);
        long one=i?SYS_setgid:SYS_setuid, pair=i?SYS_setregid:SYS_setreuid;
        long triple=i?SYS_setresgid:SYS_setresuid, fs=i?SYS_setfsgid:SYS_setfsuid;
        uint32_t a,b,c;
        if (syscall(triple+1,&a,&b,&c) || a!=own || b!=own || c!=own) return 77;
        C(0,one,r,0,0);
        C(-EINVAL,one,-1,0,0);
        C(-EPERM,one,0,0,0);
        C(0,pair,-1,r,0);
        C(-EPERM,pair,0,-1,0);
        C(-EPERM,pair,-1,0,0);
        C(0,triple,r,-1,r);
        C(0,triple,-1,-1,-1);
        C(-EPERM,triple,0,-1,-1);
        C(-EPERM,triple,-1,0,-1);
        C(-EPERM,triple,-1,-1,0);
        C(own,fs,-1,0,0);
        C(own,fs,0,0,0);
        C(own,fs,r,0,0);
        VERIFY(!syscall(triple+1,&a,&b,&c) && a==own && b==own && c==own);
    }
    C(-EPERM,SYS_setgroups,0,0,0);
    C(-EPERM,SYS_setgroups,-1,1,0);
    C(-EFAULT,SYS_capget,1,0,0);
    C(-EFAULT,SYS_capset,1,1,0);
    h.version=0;
    C(0,SYS_capget,&h,0,0);
    VERIFY(h.version==_LINUX_CAPABILITY_VERSION_3);
    h.version=0;
    C(-EINVAL,SYS_capget,&h,bits,0);
    VERIFY(h.version==_LINUX_CAPABILITY_VERSION_3);
    h.version=0;
    C(-EINVAL,SYS_capset,&h,bits,0);
    VERIFY(h.version==_LINUX_CAPABILITY_VERSION_3);
    h.pid=-1;
    C(-EINVAL,SYS_capget,&h,bits,0);
    C(-EPERM,SYS_capset,&h,1,0);
    h.pid=0x7fffffff;
    C(-ESRCH,SYS_capget,&h,bits,0);
    h.pid=syscall(SYS_gettid);
    C(-EFAULT,SYS_capget,&h,1,0);
    C(-EFAULT,SYS_capset,&h,0,0);
    const unsigned versions[] = {_LINUX_CAPABILITY_VERSION_1,_LINUX_CAPABILITY_VERSION_2,_LINUX_CAPABILITY_VERSION_3};
    for (int v=0; v<3; ++v) {
        int count=v?6:3;
        h.version=versions[v];
        for(int j=0;j<7;++j) bits[j]=17;
        C(0,SYS_capget,&h,bits,0);
        for(int j=0;j<7;++j) VERIFY(bits[j]==(j<count?0:17));
        C(0,SYS_capset,&h,bits,0);
        for(int j=0;j<count;++j) {
            bits[j]=1;
            C(-EPERM,SYS_capset,&h,bits,0);
            bits[j]=0;
        }
    }
    C(0,SYS_capget,&h,bits,0);
    for(int j=0;j<6;++j) VERIFY(!bits[j]);
    return failed;
}
'''


class Credentials(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'creds'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        if result.returncode == 77:
            self.skipTest('requires non-root equal IDs and no permitted capabilities')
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
                                         '--elf', '/creds', binary, '--', '/creds'],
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
            # Unconditionally returning success must fail flow checking. Keep
            # the setGroups block reachable so this is not just a CFG error.
            ('ArchFlow_identityCall', b'if id != 0 goto denied\np = call imageUid\nif p != 0 goto denied',
             b'if id != 0 goto done\np = call imageUid\nif p != 0 goto done', None),
            ('ArchFlow_identityCall', b'c = c & 0xffffffff\nrequest:', b'c = c & 0xffff\nrequest:', None),
            ('ArchFlow_identityCaps', b'userOk data len 1', b'userOk data len 0', None),
            ('ArchFlow_identityCaps', b'userOk header 4 1', b'userOk header 4 0', None),
            ('ArchFlow_identityCaps', b'pid != t goto denied', b'pid == t goto denied', None),
            ('ArchFlow_identityCaps', b'identityEmpty a b c d\nreturn err',
             b'identityEmpty a b c c\nreturn err', None),
            ('ArchFlow_identitySet', b'saved == err', b'saved == 0', None),
            ('ArchFlow_identityEmpty', b'bits = bits | d', b'bits = bits | c', None),
            # Change the implementation AND its exact plan. Only the independent
            # authorization laws now distinguish these from a legitimate edit.
            ('identityGroupsSafe', b'if id != 0 goto denied', b'if id != 1 goto denied',
             (b'let groups := eq (band a (lit IdentityMask)) z empty',
              b'let groups := eq (band a (lit IdentityMask)) (lit IdentityOne) empty')),
            ('identityGroupsSafe', b'if p != 0 goto denied', b'if p != 1000 goto denied',
             (b'eq uid z (ret z) denied', b'eq uid (lit 0x3e8) (ret z) denied')),
            ('identityNoGrant', b'saved == err goto done\nif saved !=',
             b'effective == err goto done\nif effective !=',
             (b'allow saved (ret z)', b'allow effective (ret z)')),
            ('identityNoBits', b'bits = bits | d', b'bits = bits | c',
             (b'eq (bor (bor (bor a b) c) d) z', b'eq (bor (bor (bor a b) c) c) z')),
        ]
        for name, before, after, pair in cases:
            with self.subTest(name=name, mutation=after):
                self.assertEqual(code.count(before), 1)
                impl.write_bytes(code.replace(before, after))
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                flow.write_bytes(plan.replace(*pair) if pair else plan)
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
