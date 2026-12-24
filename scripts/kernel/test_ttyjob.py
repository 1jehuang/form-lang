"""Controlling slave acquisition and foreground group on private PTYs."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from mutation_plan import plan_name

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
static int child(void) {
    int m,s,b,d,v,p=getpid();
    CHECK(setsid()==p);
    CHECK(signal(SIGHUP,SIG_IGN)!=SIG_ERR);
    CHECK(openpty(&m,&s,NULL,NULL,NULL)==0);
    CHECK(openpty(&b,&d,NULL,NULL,NULL)==0);
    CHECK(ioctl(s,TIOCGSID,&v)==-1 && errno==ENOTTY);
    CHECK(ioctl(s,TIOCSCTTY,0)==0);
    CHECK(ioctl(s,TIOCSCTTY,0)==0);
    CHECK(ioctl(d,TIOCSCTTY,0)==-1 && errno==EPERM);
    CHECK(ioctl(s,TIOCGSID,&v)==0 && v==p);
    CHECK(ioctl(m,TIOCGSID,&v)==0 && v==p);
    CHECK(ioctl(s,TIOCGPGRP,&v)==0 && v==p);
    CHECK(ioctl(s,TIOCSPGRP,&p)==0);
    CHECK(ioctl(m,TIOCGPGRP,&v)==0 && v==p);
    CHECK(ioctl(s,TIOCGPGRP,(void*)1)==-1 && errno==EFAULT);
    CHECK(ioctl(s,TIOCSPGRP,(void*)1)==-1 && errno==EFAULT);
    CHECK(ioctl(m,TIOCSPGRP,&p)==0);
    v=0;
    CHECK(ioctl(s,TIOCSPGRP,&v)==-1 && errno==ESRCH);
    v=-1;
    CHECK(ioctl(s,TIOCSPGRP,&v)==-1 && errno==EINVAL);
    v=0x7fffffff;
    CHECK(ioctl(s,TIOCSPGRP,&v)==-1 && errno==ESRCH);
    CHECK(ioctl(s,TIOCNOTTY,0)==0);
    CHECK(ioctl(s,TIOCGSID,&v)==-1 && errno==ENOTTY);
    CHECK(ioctl(s,TIOCGPGRP,&v)==-1 && errno==ENOTTY);
    CHECK(ioctl(d,TIOCSCTTY,0)==0);
    CHECK(ioctl(d,TIOCNOTTY,0)==0);
    return 0;
}
int main(void) {
    int status, pid=fork();
    CHECK(pid>=0);
    if (!pid) _exit(child());
    CHECK(waitpid(pid,&status,0)==pid);
    printf("ttyjob %d\n",status);
    return !!status;
}
'''


class TtyJob(unittest.TestCase):
    def test_linux_abi(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'ttyjob'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'ttyjob 0\n')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttyjob', binary, '--', '/ttyjob'],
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
            for law, old, new, plan, repl in (
                ('Claim', 'load64 g 8', 'load64 g 16', 'read64 g (lit 0x8)', 'read64 g (lit 0x10)'),
                ('Claim', 'store64 h sid 48', 'store64 h sid 56', 'store h (lit 0x30) sid', 'store h (lit 0x38) sid'),
                ('Deliver', 'v == 4', 'v == 6', 'eq v (lit 0x4)', 'eq v (lit 0x6)'),
                ('Deliver', 'load64 g Job_sid', 'load64 g Job_pgid', 'read64 g (lit 0x460)', 'read64 g (lit 0x458)'),
                ('Deliver', 'sig 128 0 0', 'sig 0 0 0', 'sig (lit 0x80)', 'sig (lit 0x0)'),
            ):
                with self.subTest(mutation=new):
                    profile.write_bytes(pinned)
                    declaration = 'Tty' + law + 'Checked'
                    for name, prefix, before, after in (
                        ('TtyJob.form', 'proc pty' + law, old, new),
                        ('TtyJobFlow.form', 'def ' + plan_name(pinned.decode(), 'pty' + law), plan, repl),
                    ):
                        left, right = (HERE / name).read_text().split(prefix, 1)
                        self.assertIn(before, right)
                        (root / name).write_text(left + prefix + right.replace(before, after, 1))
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
