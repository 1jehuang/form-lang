"""x86-64 guard inheritance. Only disposable descendants install filters."""
import subprocess
import unittest

import os
from pathlib import Path
import re
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static long nnp(void) { return prctl(PR_GET_NO_NEW_PRIVS, 0L, 0L, 0L, 0L); }
static int enable(void) { return prctl(PR_SET_NO_NEW_PRIVS, 1L, 0L, 0L, 0L); }
static int deny(unsigned nr, unsigned error) {
    struct sock_filter code[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, 0),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, nr, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | error),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = {4, code};
    return syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);
}
static int inherited(void) {
    return nnp() == 1 && prctl(PR_GET_SECCOMP, 0L, 0L, 0L, 0L) == 2 &&
           syscall(SYS_getppid) == -1 && errno == EACCES;
}
static int normal(void) { return syscall(SYS_getpgid, 0) >= 0; }
static void *local(void *token) {
    return !enable() && nnp() == 1 ? token : NULL;
}
static void *worker(void *token) {
    return inherited() && normal() && !deny(SYS_getpgid, EBUSY) &&
           syscall(SYS_getpgid, 0) == -1 && errno == EBUSY && inherited() ? token : NULL;
}
static int thread(void *(*fn)(void *)) {
    pthread_t t;
    void *result;
    int token;
    return !pthread_create(&t, NULL, fn, &token) && !pthread_join(t, &result) && result == &token;
}
static int reap(pid_t p) {
    int status;
    return p > 0 && waitpid(p, &status, 0) == p && WIFEXITED(status) ? WEXITSTATUS(status) : 255;
}
static int exercise(char *path) {
    long old = nnp();
    if (old < 0 || syscall(SYS_getppid) < 0 || !normal()) return 200;
    CHECK(thread(local) && nnp() == old);
    CHECK(!enable() && nnp() == 1);
    if (deny(SYS_getppid, EACCES)) return 200;
    CHECK(inherited() && normal());
    CHECK(thread(worker) && normal() && inherited());
    pid_t p = fork();
    if (!p) {
        if (!inherited() || !normal()) _exit(1);
        char *args[] = {path, "again", NULL};
        char *env[] = {NULL};
        execve(path, args, env);
        _exit(2);
    }
    CHECK(!reap(p) && inherited() && normal());
    return 0;
}
int main(int argc, char **argv) {
    if (argc == 2) return !(inherited() && normal());
    pid_t p = fork();
    if (!p) _exit(exercise(argv[0]));
    int result = reap(p);
    if (!result) puts("guard-inherit-ok");
    return result;
}
'''

class GuardInheritance(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def frame(self, status):
        result = subprocess.run([FORM, '--proof-frame', 'Clone.form', 'frame'],
                                cwd=self.cwd, capture_output=True, timeout=600)
        self.assertEqual(result.returncode, status, result.stderr)
        return result.stderr

    def test_guards(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        self.frame(0)
        frame = self.cwd / 'frame'
        good = frame.read_bytes()
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_text()
        # Mutate the corresponding sequence/seal expectations too. For stores,
        # even update the offsets in the new proof: GuardAway must reject them.
        transfer = 'inheritRange (lit 0x80) (lit 0x380) reset'
        wrong = 'copy (plus {} (lit 0x80)) (plus {} (lit 0x80)) (lit 0x380) (fun (u : V) => reset)'
        for code, bad, plan, changed, count in (
            ('call kCopy dst src 896', 'call kCopy dst src 368', transfer,
             transfer.replace('0x380', '0x170'), 3),
            ('src = parent + 128', 'src = leader + 128', transfer,
             wrong.format('child', 'leader'), 3),
            ('dst = child + 128', 'dst = parent + 128', transfer,
             wrong.format('parent', 'parent'), 3),
            ('store64 child stack 416', 'store64 child stack 496',
             '0x1a0', '0x1f0', 5),
            ('store64 child 0 208', 'store64 child 0 496',
             '0xd0', '0x1f0', 4),
        ):
            with self.subTest(code=code):
                profile.write_text(pinned)
                for module, old, new in [('Clone', code, bad), ('CloneFlow', plan, changed)]:
                    path = self.cwd / (module + '.form')
                    text = (HERE / path.name).read_text()
                    self.assertEqual(text.count(old), 1 if module == 'Clone' else count)
                    path.write_text(text.replace(old, new))
                stale = self.frame(1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale)
                self.assertIsNotNone(digest, stale)
                profile.write_text(re.sub(r'(?m)^module Clone \w+$',
                                          'module Clone ' + digest[1].decode(), pinned))
                self.assertEqual(self.frame(1), b'declaration guardInherited failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-pthread', '-O2', '-fno-stack-protector',
                        '-x', 'c', '-', '-o', binary], input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=15)
        if result.returncode == 200:
            self.skipTest('native prerequisite syscalls or filter installation unavailable')
        self.assertEqual(result.returncode, 0, result.stderr)
        output = result.stdout
        self.assertEqual(output, b'guard-inherit-ok\n')
        return binary, output

    def test_linux(self):
        self.native()

    def test_guest(self):
        import test_machine
        binary, native = self.native()
        app = test_machine.FormApplications()
        self.addCleanup(app.doCleanups)
        app.setUp()
        app.elf('/guardinherit', binary)
        self.assertEqual(app.launch('/guardinherit'), 'Form Kernel: x86_64\n' + native.decode())


if __name__ == '__main__':
    unittest.main()
