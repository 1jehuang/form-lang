"""Background TIOCSPGRP exemptions on a private controlling slave."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <pty.h>
#include <signal.h>
#include <stdio.h>
#include <sys/ioctl.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int background(int s, int leader) {
    int me=getpid(), v;
    sigset_t set;
    CHECK(setpgid(0,0)==0);
    CHECK(tcgetpgrp(s)==leader);
    CHECK(signal(SIGTTOU,SIG_DFL)!=SIG_ERR);
    CHECK(sigemptyset(&set)==0 && sigaddset(&set,SIGTTOU)==0);
    CHECK(sigprocmask(SIG_BLOCK,&set,NULL)==0);
    CHECK(ioctl(s,TIOCSPGRP,(void*)1)==-1 && errno==EFAULT);
    v=-1;
    CHECK(ioctl(s,TIOCSPGRP,&v)==-1 && errno==EINVAL);
    v=0x7fffffff;
    CHECK(ioctl(s,TIOCSPGRP,&v)==-1 && errno==ESRCH);
    CHECK(tcgetpgrp(s)==leader);
    CHECK(tcsetpgrp(s,me)==0 && tcgetpgrp(s)==me);
    CHECK(sigprocmask(SIG_UNBLOCK,&set,NULL)==0);
    CHECK(tcsetpgrp(s,leader)==0 && tcgetpgrp(s)==leader);
    CHECK(signal(SIGTTOU,SIG_IGN)!=SIG_ERR);
    CHECK(tcsetpgrp(s,me)==0 && tcgetpgrp(s)==me);
    CHECK(tcsetpgrp(s,leader)==0);
    return 0;
}
static int child(void) {
    int m,s,p=getpid(),pid,status;
    CHECK(setsid()==p);
    CHECK(signal(SIGHUP,SIG_IGN)!=SIG_ERR);
    CHECK(openpty(&m,&s,NULL,NULL,NULL)==0);
    CHECK(ioctl(s,TIOCSCTTY,0)==0);
    pid=fork();
    CHECK(pid>=0);
    if (!pid) _exit(background(s,p));
    CHECK(waitpid(pid,&status,WUNTRACED)==pid);
    if (WIFSTOPPED(status)) {
        kill(pid,SIGKILL);
        waitpid(pid,NULL,0);
        return __LINE__;
    }
    CHECK(status==0 && tcgetpgrp(s)==p);
    return 0;
}
int main(void) {
    int status, pid=fork();
    CHECK(pid>=0);
    if (!pid) _exit(child());
    CHECK(waitpid(pid,&status,0)==pid);
    printf("ttyforeground %d\n",status);
    return !!status;
}
'''


class TtyForeground(unittest.TestCase):
    def test_linux_abi(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'ttyforeground'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'ttyforeground 0\n')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttyforeground', binary, '--', '/ttyforeground'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_guards(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'TtyJob', 'TtyJobFlow', 'TtyJobLaw', 'Words', 'Samples', 'Frame', 'Logic', 'Charges'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'TtyJob.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for old, new, plan, repl in (
                ('owner == 0', 'owner == 1', 'eq owner (lit 0x0)', 'eq owner (lit 0x1)'),
                ('owner != sid', 'owner != g', 'eq owner sid', 'eq owner g'),
                ('load64 g Job_pgid', 'load64 g Job_sid', 'read64 g (lit 0x458)', 'read64 g (lit 0x460)'),
                ('0x200000', '0x100000', '0x200000', '0x100000'),
                ('load64 pg 736', 'load64 pg 704', 'read64 pg (lit 0x2e0)', 'read64 pg (lit 0x2c0)'),
                ('v != 1', 'v != 2', 'eq v (lit 0x1)', 'eq v (lit 0x2)'),
                ('userOk arg 4 0', 'userOk arg 2 0', 'userOk arg (lit 0x4)', 'userOk arg (lit 0x2)'),
                ('0x7fffffff', '0xffffffff', '0x7fffffff', '0xffffffff'),
                ('pg == 0', 'pg == 1', 'eq pg (lit 0x0)', 'eq pg (lit 0x1)'),
                ('identityGroup pg sid', 'identityGroup pg 0', 'identityGroup pg sid', 'identityGroup pg (lit 0x0)'),
                ('store64 h pg 56', 'store64 h pg 48', 'store h (lit 0x38) pg', 'store h (lit 0x30) pg'),
            ):
                with self.subTest(mutation=new):
                    profile.write_bytes(pinned)
                    declaration = 'TtyForegroundChecked'
                    for name, prefix, before, after in (
                        ('TtyJob.form', 'set:', old, new),
                        ('TtyJobFlow.form', 'eq request (lit 0x5410)', plan, repl),
                    ):
                        left, right = (HERE / name).read_text().split(prefix, 1)
                        self.assertIn(before, right)
                        (root / name).write_text(left + prefix + right.replace(before, after, 1 if old.startswith('owner') else -1))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module TtyJob [0-9a-f]{64}$',
                                             b'module TtyJob ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
