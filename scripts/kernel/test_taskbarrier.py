"""Private membarrier admission and x86-64 Linux comparison."""
import subprocess
import unittest

import os
from pathlib import Path
import re
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


# Avoid runtime startup registration. Linux can advertise additional bits.
PROBE = r'''
static long call(long n, long a, long b, long c) {
    register long d asm("r10") = 0;
    asm volatile("syscall" : "+a"(n) : "D"(a), "S"(b), "d"(c), "r"(d)
                 : "rcx", "r11", "memory");
    return n;
}
#define mb(c,f) call(324,c,f,0)
#define check(p) do { if (!(p)) call(60,__LINE__,0,0); } while (0)
asm(".global _start\n_start: mov %rsp,%rdi; call probe; ud2");
void probe(long *stack) {
    check(mb(8,0) == -1);
    if (*stack == 3) {
        check(call(1,1,(long)"private-ok\n",11) == 11);
        call(60,0,0,0);
    }
    long mask = mb(0,0);
    check(mask >= 0 && (mask & 24) == 24);
    if (*stack == 2) check(mask == 24);
    check(mb(0,1) == -22 && mb(24,0) == -22);
    check(mb(16,1) == -22 && mb(8,0) == -1);
    check(mb(16,0) == 0 && mb(16,0) == 0);
    check(mb(8,1) == -22 && mb(8,0) == 0);
    check(mb(0x100000008L,0x100000000L) == 0);
    long pid = call(57,0,0,0);
    if (!pid) call(60,mb(8,0) != 0,0,0);
    int status = -1;
    check(pid > 0 && call(61,pid,(long)&status,0) == pid && !status);
    check(mb(8,0) == 0);
    long args[] = {stack[1],stack[1],stack[1],0};
    call(59,stack[1],(long)args,0);
    call(60,99,0,0);
}
'''


class TaskBarrier(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def frame(self, status):
        result = subprocess.run([FORM, '--proof-frame', 'Platform.form', 'frame'],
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
        for code, bad, plan, changed in (
            ('if x != 1 goto denied', 'if x != 0 goto denied',
             'eq state one (ret z)', 'eq state z (ret z)'),
            ('x = call cpuCount\nif x != 1', 'x = call cpuCount\nif x != 2',
             'eq n one (eq (band flags', 'eq n (lit 0x2) (eq (band flags'),
            ('if flags != 0 goto invalid\ncommand', 'if flags != 1 goto invalid\ncommand',
             '0xffffffff)) z dispatch bad', '0xffffffff)) one dispatch bad'),
            ('store64 g 1 1184', 'store64 g 0 1184',
             'write64 g slot one', 'write64 g slot z'),
            ('if nr == 324 goto barrier', 'if nr == 325 goto barrier',
             'eq nr (lit 0x144) (barrier a b (fun (result : V) => ret result)) (rest frame nr a b))))', 'eq nr (lit 0x145) (barrier a b (fun (result : V) => ret result)) (rest frame nr a b))))'),
            ('value = call platformBarrier a b', 'value = call platformBarrier b a',
             'eq nr (lit 0x144) (barrier a b (fun (result : V) => ret result)) (rest frame nr a b))))', 'eq nr (lit 0x144) (barrier b a (fun (result : V) => ret result)) (rest frame nr a b))))'),
            ('return 24\ndenied:', 'return 25\ndenied:', None, None),
        ):
            with self.subTest(code=code):
                profile.write_text(pinned)
                for module, old, new in [('Platform', code, bad), ('PlatformFlow', plan, changed)]:
                    if old:
                        path = self.cwd / (module + '.form')
                        text = (HERE / path.name).read_text()
                        self.assertEqual(text.count(old), 1)
                        path.write_text(text.replace(old, new))
                    else:
                        shutil.copyfile(HERE / 'PlatformFlow.form', self.cwd / 'PlatformFlow.form')
                stale = self.frame(1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale)
                self.assertIsNotNone(digest, stale)
                profile.write_text(re.sub(r'(?m)^module Platform \w+$',
                                          'module Platform ' + digest[1].decode(), pinned))
                name = b'BarrierChecked' if plan else b'ArchFlow_platformBarrier'
                if plan and plan.startswith('eq nr'):
                    name = b'BarrierRouteChecked'
                self.assertEqual(self.frame(1), b'declaration ' + name + b' failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-nostdlib', '-static', '-O2', '-fno-stack-protector',
                        '-x', 'c', '-', '-o', binary], input=PROBE.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=15)
        self.assertEqual(output, b'private-ok\n')
        return binary, output

    def test_linux(self):
        self.native()

    def test_guest(self):
        import test_machine
        binary, output = self.native()
        runner = test_machine.FormDirect()
        runner.guest('--file', '/probe', binary, '--', '/probe', 'guest', output=output)


if __name__ == '__main__':
    unittest.main()
