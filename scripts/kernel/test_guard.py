"""Enforce ordinary defensive syscall policies, including a composed chain."""
from pathlib import Path
import shutil
import subprocess
import unittest

import test_machine

HERE = Path(__file__).resolve().parent
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define LOAD(k) BPF_STMT(BPF_LD|BPF_W|BPF_ABS, (k))
#define EQ(k,t,f) BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K, (k),(t),(f))
#define RET(k) BPF_STMT(BPF_RET|BPF_K, (k))
#define PASS RET(SECCOMP_RET_ALLOW)
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int apply(struct sock_filter *p, int count) {
    struct sock_fprog f = {count,p};
    return syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &f);
}
static int restrict_call(unsigned nr, unsigned decision) {
    struct sock_filter rules[] = {LOAD(0), EQ(nr,0,1), RET(decision), PASS};
    return apply(rules,4);
}
static int run(int which) {
    CHECK(!prctl(PR_SET_NO_NEW_PRIVS,1,0,0,0));
    CHECK(!restrict_call(SYS_getppid, SECCOMP_RET_ERRNO | EACCES));
    CHECK(syscall(SYS_getppid)==-1 && errno==EACCES);
    if(which) {
        unsigned action = which==1 ? SECCOMP_RET_KILL_PROCESS : SECCOMP_RET_KILL_THREAD;
        CHECK(!restrict_call(SYS_getppid,action));
        CHECK(!restrict_call(SYS_getppid,SECCOMP_RET_ERRNO | EINVAL));
        syscall(SYS_getppid);
        return 99;
    }
    CHECK(!restrict_call(SYS_getppid, SECCOMP_RET_ERRNO | EPIPE));
    CHECK(!restrict_call(SYS_getppid, SECCOMP_RET_ALLOW));
    /* Equal classes select the newer errno. A synthetic errno is not a
       broken-pipe write, even when a newer rule explicitly allows a call. */
    CHECK(syscall(SYS_getppid)==-1 && errno==EPIPE);
    CHECK(!restrict_call(SYS_getppid,SECCOMP_RET_ERRNO | 0xffff));
    CHECK(syscall(SYS_getppid)==-1 && errno==4095);
    int fd=dup(1);
    CHECK(fd>=0 && !restrict_call(SYS_close,SECCOMP_RET_ERRNO));
    CHECK(!close(fd) && dup(fd)>=0);
    /* Exercise all six register words and both halves, most importantly r10.
       No guest pointer is an operand. Extra args to getpid are ignored by it. */
    long args[]={0x1111111122222222L,0x3333333344444444L,0x5555555566666666L,
                 0x7777777788888888L,0x99999999aaaaaaaaUL,0xbbbbbbbbccccccccUL};
    for(unsigned i=0;i<12;++i) {
        uint32_t value=(unsigned long)args[i/2]>>(32*(i%2));
        struct sock_filter code[]={LOAD(0),EQ(SYS_getpid,0,5),
            LOAD(4),EQ(AUDIT_ARCH_X86_64,0,3),LOAD(16+4*i),EQ(value,0,1),
            RET(SECCOMP_RET_ERRNO | (100+i)),PASS};
        CHECK(!apply(code,8));
        CHECK(syscall(SYS_getpid,args[0],args[1],args[2],args[3],args[4],args[5])==-1);
        CHECK(errno==(int)(100+i));
    }
    CHECK(syscall(SYS_getpid,0,0,0,0,0,0)>0);
    return 0;
}
int main(void) {
    for(int i=0;i<3;++i) {
        int status;
        pid_t p=fork();
        CHECK(p>=0);
        if(!p) {
            struct rlimit limit={0,0};
            (void)setrlimit(RLIMIT_CORE,&limit);
            _exit(run(i));
        }
        CHECK(waitpid(p,&status,0)==p);
        if(i) CHECK(WIFSIGNALED(status) && WTERMSIG(status)==SIGSYS);
        else CHECK(WIFEXITED(status) && WEXITSTATUS(status)==0);
        CHECK(syscall(SYS_getppid)>=0);
    }
    puts("registers, precedence, errno, SIGSYS ok");
    return 0;
}
'''


class Guard(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def oracle(self):
        path = self.cwd / 'guard'
        subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror', '-x', 'c', '-', '-o', path],
                       input=PROBE.encode(), cwd=self.cwd, timeout=30, check=True)
        result = subprocess.run([path], cwd=self.cwd, capture_output=True, timeout=20)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, b'registers, precedence, errno, SIGSYS ok\n')
        return path, result.stdout

    def test_native(self):
        self.oracle()

    def test_guest(self):
        path, expected = self.oracle()
        for backend, cpus in (('--kvm', '1'), ('--tcg', '1'), ('--kvm', '2')):
            with self.subTest(backend=backend, cpus=cpus):
                result = subprocess.run([self.args[0], backend, '--report', '--memory', '256',
                                         '--cpus', cpus,
                                         '--elf', '/guard', path, '--', '/guard'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + expected +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        # Corrupt both the implementation and corresponding exact plan, so
        # acceptance must fail at the observation rather than the source pin.
        cases = (
            ('GuardLayout', 'Frame_r10', 'Frame_rcx', 'read64 frame (lit 0x28)', 'read64 frame (lit 0x60)'),
            ('GuardLayout', '0xc000003e', '0xc000003d', '0xc000003e', '0xc000003d'),
            ('GuardStart', 'left = 32768', 'left = 32769', 'lit 0x8000)', 'lit 0x8001)'),
            ('GuardChoose', 'n > 4096', 'n > 4097', 'lt (lit 0x1000)', 'lt (lit 0x1001)'),
            ('GuardChoose', 'node + 24', 'node + 16', 'plus node (lit 0x18)', 'plus node (lit 0x10)'),
            ('GuardChoose', 'score = value & 0xffff0000', 'score = value & 0xffffffff',
             'band value12 (lit 0xffff0000)', 'band value12 (lit 0xffffffff)'),
            ('GuardCharge', 'left = left - 4', 'left = left - 3', 'sat left (lit 0x4)', 'sat left (lit 0x3)'),
            ('GuardOutcome', 'head < 2', 'head < 3', 'lt head3 (lit 0x2)', 'lt head3 (lit 0x3)'),
            ('GuardOutcome', 'err <= 4095', 'err <= 4096', 'lt (lit 0xfff) (band', 'lt (lit 0x1000) (band'),
            ('GuardOutcome', 'taskRetire 31 1', 'taskRetire 31 0',
             'taskRetire (lit 0x1f) (lit 0x1)', 'taskRetire (lit 0x1f) (lit 0x0)'),
            ('GuardOutcome', '0xffffffffffffeffe', '0xffffffffffffefff',
             '0xffffffffffffeffe', '0xffffffffffffefff'),
            ('TrapPolicy', 'if log == 2 goto checked', 'if log == 2 goto syscall',
             'eq logging (lit 0x2) run', 'eq logging (lit 0x2) (jcall frame logging)'),
            ('TrapPolicy', 'result != 0x7fff0000', 'result != 0x7fff0001',
             'eq code (lit 0x7fff0000)', 'eq code (lit 0x7fff0001)'),
        )
        current = None
        for law, a, b, x, y in cases:
            unit, flow = ('Supervisor', 'TrapFlow') if law == 'TrapPolicy' else ('Guard', 'GuardFlow')
            if current != unit:
                baseline = self._valid_frame(unit)
                current = unit
            with self.subTest(law=law, mutation=b):
                for name, before, after in ((unit, a, b), (flow, x, y)):
                    path = self.cwd / (name + '.form')
                    text = (HERE / path.name).read_text()
                    self.assertIn(before, text)
                    path.write_text(text.replace(before, after))
                shutil.copyfile(HERE / 'Architecture.form', self.cwd / 'Architecture.form')
                self._assert_repinned_rejected(baseline, law.encode())


if __name__ == '__main__':
    unittest.main()
