"""Linux child-only validation and guest subset checks."""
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
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define END {6, 0, 0, SECCOMP_RET_ALLOW}
static int install(struct sock_filter *code, unsigned short n) {
    struct sock_fprog p = {n, code};
    return syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &p) ? -errno : 0;
}
int main(int argc, char **argv) {
    struct sock_filter large[4097] = {END};
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) || install(large, 1)) return 100;
    CHECK(install(large, 0) == -EINVAL);
    for (int i=1; i<4097; i++) large[i]=large[0];
    CHECK(install(large, 4097) == -EINVAL);
    struct sock_filter rows[][2] = {
        {{0x20,0,0,1}, END}, {{0x20,0,0,64}, END},
        {{0x15,1,0,0}, END}, {{0x15,0,1,0}, END},
        {{5,0,0,1}, END}, {{5,0,0,0xffffffff}, END},
        {END, {0,0,0,0}}, {END, {0x20,0,0,2}},
    };
    for (unsigned i=0; i<sizeof(rows)/sizeof(rows[0]); i++)
        CHECK(install(rows[i],2) == -EINVAL);
    if (argc == 2) {
        // Outside the guest subset. Never install these on native Linux.
        struct sock_filter extra[][2] = {
            {{4,0,0,1}, END}, {{0x106,0,0,SECCOMP_RET_ALLOW}, END},
            {END, {6,0,0,SECCOMP_RET_LOG}}, {END, {6,0,0,SECCOMP_RET_TRACE}},
            {END, {6,0,0,SECCOMP_RET_USER_NOTIF}}, {END, {0x16,0,0,0}},
        };
        for (unsigned i=0; i<sizeof(extra)/sizeof(extra[0]); i++)
            CHECK(install(extra[i],2) == -EINVAL);
    }
    struct sock_filter ok[] = {
        {0x20,0,0,60}, {0x80,0,0,0}, {0x00,0,0,7}, {0x54,0,0,7},
        {0x44,0,0,8}, {0xa4,0,0,3}, {0x25,0,0,0}, {0x35,0,0,0},
        {0x45,0,0,0}, {5,0,0,1}, END, END,
    };
    CHECK(install(ok,sizeof(ok)/sizeof(ok[0])) == 0);
    CHECK(install(large,4096) == 0);
    puts("validated");
    return 0;
}
'''


class GuardVerify(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'guardverify'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        if result.returncode == 100:
            self.skipTest("native no_new_privs or filter unavailable")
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
                app.args[1:] = [backend, '--report', '--memory', '256']
                app.elf('/guardverify', binary)
                self.assertEqual(app.launch('/guardverify', 'guest'),
                                 'Form Kernel: x86_64\n' + expected.decode())

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        impl = self.cwd / 'GuardVerify.form'
        flow = self.cwd / 'GuardVerifyFlow.form'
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
            ('ArchFlow_guardValid_scan', b'load16 code', b'load8 code', None),
            ('GVEntryChecked', b'len > 4096', b'len > 4097', (b'0x1000', b'0x1001')),
            ('GVStepChecked', b'jt >= len', b'jf >= len', (b'lt jt left', b'lt jf left')),
            ('GVStepChecked', b'jf >= len', b'jt >= len', (b'lt jf left', b'lt jt left')),
            ('GVStepChecked', b'k >= len', b'op >= len', (b'lt k left', b'lt op left')),
            ('GVStepChecked', b'k & 3', b'k & 1', (b'band k (lit 0x3)', b'band k (lit 0x1)')),
            ('GVStepChecked', b'k > 60', b'k > 64', (b'0x3c', b'0x40')),
            ('GVStepChecked', b'0x50000', b'0x70000', (b'0x50000', b'0x70000')),
            ('GVStepChecked', b'len - 1', b'len - 0', (b'sat len (lit 0x1)', b'sat len (lit 0x0)')),
            ('GVStepChecked', b'code + 8', b'code + 16', (b'plus code (lit 0x8)', b'plus code (lit 0x10)')),
            ('GVStepChecked', b'if len == 0 goto good', b'if len != 0 goto good',
             (b'eq left z (ret (lit 0x1)) next', b'eq left z next (ret (lit 0x1))')),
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
                updated, count = re.subn(rb'(?m)^module GuardVerify [0-9a-f]{64}$',
                                         b'module GuardVerify ' + digest[1], old)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {name} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
