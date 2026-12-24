"""Guest proc idle snapshots, native ABI oracle and repinned flow mutations."""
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
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/sysinfo.h>
#include <sys/utsname.h>
#include <unistd.h>

#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)
static char buf[16384];
static int snapshot(const char *path) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return 0;
    size_t n = 0;
    for (;;) {
        if (n + 37 >= sizeof buf) return 0;
        ssize_t r = read(fd, buf+n, 37);
        if (r < 0) return 0;
        if (!r) break;
        n += r;
    }
    buf[n] = 0;
    return n && buf[n-1] == '\n' && strlen(buf) == n && close(fd) == 0;
}
static int stamp(char **p, char end, unsigned long *seconds) {
    char *q;
    if (**p < '0' || **p > '9') return 0;
    *seconds = strtoul(*p,&q,10);
    if (*q != '.' || q[1] < '0' || q[1] > '9' || q[2] < '0' || q[2] > '9' || q[3] != end)
        return 0;
    *seconds = *seconds * 100 + (q[1]-'0')*10 + q[2]-'0';
    *p = q+4;
    return 1;
}
static int pair(unsigned long *up, unsigned long *idle) {
    char *p = buf;
    return snapshot("/proc/uptime") && stamp(&p,' ',up) && stamp(&p,'\n',idle) && !*p;
}
int main(int argc, char **argv) {
    unsigned long a,b,x,y;
    CHECK(pair(&a,&x));
    for (int i=0; i<3; i++) {
        CHECK(!usleep(80000) && pair(&b,&y));
        /* Host idle sums across CPUs and can stay flat under saturation. */
        CHECK(b>a && y>=x);
        if (argc>1) CHECK(y>x && y<=b && y-x<=b-a);
        a=b; x=y;
    }
    puts("proc idle ok");
    return 0;
}
'''


class ProcIdle(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'procidle'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'proc idle ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/procidle', binary, '--', '/procidle', 'guest'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        arch = self.cwd / 'Architecture.form'
        frame = self.cwd / 'frame'
        for module, flow, law, old, new, before, after in (
            ('ProcSystem', 'ProcSystemFlow', 'IdleChargeChecked',
             'delta = delta - start', 'delta = start - delta',
             'sat finish start', 'sat start finish'),
            ('ProcSystem', 'ProcSystemFlow', 'IdleChargeChecked',
             'call kIdle\ndelta = call kTicks', 'delta = call kTicks\ncall kIdle',
             'halt (fun (ignored : V) => ticks (fun (finish : V) =>',
             'ticks (fun (finish : V) => halt (fun (ignored : V) =>'),
            ('Task', 'ScheduleFlow', 'IdleBoundaryChecked',
             'call procIdle\ncall kCheckBudget', 'call kCheckBudget\ncall procIdle',
             'idle (fun (a : V) => budget', 'budget (fun (a : V) => idle'),
            ('Task', 'ScheduleFlow', 'IdleBoundaryChecked',
             'remaining = remaining - 1', 'remaining = remaining - 2',
             'left := sat remaining (lit 0x1)', 'left := sat remaining (lit 0x2)'),
        ):
            with self.subTest(change=new):
                def check():
                    return subprocess.run([FORM, '--proof-frame', module+'.form', frame],
                                          cwd=self.cwd, capture_output=True, timeout=600)

                for name in ('Architecture', module, flow):
                    shutil.copyfile(HERE / (name+'.form'), self.cwd / (name+'.form'))
                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                good = frame.read_bytes()
                self.assertTrue(good)
                for name, a, b in ((module, old, new), (flow, before, after)):
                    path = self.cwd / (name+'.form')
                    text = path.read_text()
                    self.assertEqual(text.count(a), 1, a)
                    path.write_text(text.replace(a, b))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.search(rb'computed SHA256: ([0-9a-f]{64})', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                arch.write_text(re.sub(rf'(?m)^module {module} .*$',
                                       f'module {module} '+digest[1].decode(), arch.read_text()))
                bad = check()
                self.assertEqual(bad.returncode, 1)
                self.assertEqual(bad.stderr, f'declaration {law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
