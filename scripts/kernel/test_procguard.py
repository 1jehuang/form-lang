"""Leader guard status relative to inherited host filters. Install in child only."""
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
#include <fcntl.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stdio.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int snapshot(int nnp, int mode, int *count) {
    char buf[8192], expected[128];
    int fd = open("/proc/self/status", O_RDONLY), used = 0;
    CHECK(fd >= 0);
    for (;;) {
        CHECK(used + 97 < sizeof buf);
        int r = read(fd, buf + used, 97);
        CHECK(r >= 0);
        if (!r) break;
        used += r;
    }
    CHECK(!close(fd));
    buf[used] = 0;
    char *p = strstr(buf, "\nNoNewPrivs:\t");
    CHECK(p && !strstr(p + 1, "\nNoNewPrivs:"));
    CHECK(sscanf(p, "\nNoNewPrivs:\t%*d\nSeccomp:\t%*d\nSeccomp_filters:\t%d", count) == 1);
    CHECK(*count >= 0 && mode == (*count ? 2 : 0));
    snprintf(expected, sizeof expected, "\nNoNewPrivs:\t%d\nSeccomp:\t%d\nSeccomp_filters:\t%d\n",
             nnp, mode, *count);
    CHECK(!strncmp(p, expected, strlen(expected)));
    CHECK(prctl(PR_GET_NO_NEW_PRIVS, 0L, 0L, 0L, 0L) == nnp);
    CHECK(prctl(PR_GET_SECCOMP, 0L, 0L, 0L, 0L) == mode);
    return 0;
}
static int child(int mode, int base) {
    struct sock_filter allow[] = { BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW) };
    struct sock_fprog prog = {1, allow};
    int n;
    CHECK(!prctl(PR_SET_NO_NEW_PRIVS, 1L, 0L, 0L, 0L));
    CHECK(!snapshot(1, mode, &n) && n == base);
    CHECK(!syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog));
    CHECK(!snapshot(1, 2, &n) && n == base + 1);
    CHECK(!prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog, 0L, 0L));
    CHECK(!snapshot(1, 2, &n) && n == base + 2);
    return 0;
}
int main(int argc, char **argv) {
    int nnp = prctl(PR_GET_NO_NEW_PRIVS, 0L, 0L, 0L, 0L);
    int mode = prctl(PR_GET_SECCOMP, 0L, 0L, 0L, 0L);
    int base, after, status;
    CHECK(nnp == 0 || nnp == 1);
    CHECK(!snapshot(nnp, mode, &base));
    if (argc > 1) CHECK(!nnp && !mode && !base);
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) _exit(child(mode, base));
    CHECK(waitpid(pid, &status, 0) == pid && status == 0);
    CHECK(!snapshot(nnp, mode, &after) && after == base);
    puts("procguard ok");
    return 0;
}
'''


class ProcGuard(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'procguard'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30, text=True)
        self.assertEqual(native, 'procguard ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        from test_machine import FormApplications
        binary, expected = self.oracle()
        app = FormApplications()
        self.addCleanup(app.doCleanups)
        app.setUp()
        app.elf('/procguard', binary)
        self.assertEqual(app.launch('/procguard', 'fresh'), 'Form Kernel: x86_64\n' + expected)

    def test_repinned(self):
        for name in ('Architecture', 'ProcIdentity', 'ProcIdentityFlow', 'ProcIdentityLaw', 'Frame', 'Words', 'Samples', 'Charges', 'Logic'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'ProcIdentity.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, declaration, pair in (
            ('piGuard out leader\nreturn', 'piGuard out self\nreturn', 'PiSources',
             ('guard out leader ret', 'guard out self ret')),
            ('leader 496', 'leader 488', 'PiProjection', ('0x1f0', '0x1e8')),
            ('node & 1', 'node & 2', 'PiProjection', ('band raw (lit 0x1)', 'band raw (lit 0x2)')),
            ('0xfffffffffffffffe', '0xfffffffffffffffc', 'PiProjection',
             ('0xfffffffffffffffe', '0xfffffffffffffffc')),
            ('n = 2\nmode:', 'n = 1\nmode:', 'PiProjection', ('mode (lit 0x2)', 'mode (lit 0x1)')),
            ('n >= 6554', 'n >= 6555', 'PiTraversal', ('0x199a', '0x199b')),
            ('load64 node', 'load64 node 8', 'PiTraversal', ('read64 node z', 'read64 node (lit 0x8)')),
            ('n + 1\ngoto walk', 'n + 2\ngoto walk', 'PiTraversal',
             ('walk out prev (plus n (lit 0x1))', 'walk out prev (plus n (lit 0x2))')),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                source = (HERE / 'ProcIdentity.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.cwd / 'ProcIdentity.form').write_text(source.replace(before, after))
                plan = (HERE / 'ProcIdentityFlow.form').read_text()
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                    plan = plan.replace(*pair)
                (self.cwd / 'ProcIdentityFlow.form').write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module ProcIdentity [0-9a-f]{64}$',
                                         b'module ProcIdentity ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
