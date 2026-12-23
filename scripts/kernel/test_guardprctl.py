"""Only the disposable probe process installs a getppid errno filter."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stdio.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define MODE prctl(PR_GET_SECCOMP,0L,0L,0L,0L)
#define GET prctl(PR_GET_NO_NEW_PRIVS,0L,0L,0L,0L)
#define SET prctl(PR_SET_NO_NEW_PRIVS,1L,0L,0L,0L)
static int denied(void) {
    errno = 0;
    return syscall(SYS_getppid) == -1 && errno == EDOM;
}
int main(int argc, char **argv) {
    int guest = !strcmp(argv[0], "/guardprctl");
    int initial = MODE;
    if (!guest && (initial < 0 || syscall(SYS_getppid) < 0)) return 77;
    if (guest) CHECK(initial == 0 && GET == 0);
    CHECK(initial == 0 || initial == 2);
    int enabled = SET;
    if (enabled && !guest) return 77;
    CHECK(enabled == 0);
    CHECK(GET == 1 && MODE == initial);
    CHECK(prctl(PR_SET_SECCOMP,3L,0L,0L,0L) == -1 && errno == EINVAL);
    struct sock_filter code[] = {
        BPF_STMT(BPF_LD|BPF_W|BPF_ABS, 0),
        BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K, SYS_getppid, 0, 1),
        BPF_STMT(BPF_RET|BPF_K, SECCOMP_RET_ERRNO | EDOM),
        BPF_STMT(BPF_RET|BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = {sizeof code / sizeof code[0], code};
    int rc = prctl(PR_SET_SECCOMP, 2L, &prog, 0L, 0L);
    if (!guest && rc && (errno == EPERM || errno == EACCES || errno == ENOSYS)) return 77;
    CHECK(rc == 0);
    ((volatile struct sock_filter *)code)[2].k = SECCOMP_RET_ALLOW;
    CHECK(MODE == 2 && GET == 1 && denied());
    CHECK(SET == 0 && SET == 0 && GET == 1 && MODE == 2 && denied());
    CHECK(prctl(PR_SET_NO_NEW_PRIVS,0L,0L,0L,0L) == -1 && errno == EINVAL);
    CHECK(GET == 1 && MODE == 2 && denied());
    puts("prctl policy preserved");
    return 0;
}
'''


class GuardPrctl(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.binary = Path(tmp.name) / 'guardprctl'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', self.binary],
                       input=PROBE, text=True, check=True, timeout=30)

    def oracle(self):
        result = subprocess.run([self.binary], text=True, capture_output=True, timeout=15)
        if result.returncode == 77:
            self.skipTest('native policy prevents seccomp comparison')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, 'prctl policy preserved\n')
        return result.stdout

    def test_native(self):
        self.oracle()

    def test_guest(self):
        import test_machine
        app = test_machine.FormApplications()
        app.setUp()
        self.addCleanup(app.doCleanups)
        app.elf('/guardprctl', self.binary)
        output = app.launch('/guardprctl')
        self.assertEqual(output, 'Form Kernel: x86_64\nprctl policy preserved\n')
        self.assertEqual(output, 'Form Kernel: x86_64\n' + self.oracle())


if __name__ == '__main__':
    unittest.main()
