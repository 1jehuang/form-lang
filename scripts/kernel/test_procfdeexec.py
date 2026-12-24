"""Canonical proc-fd execution and fail-closed guest differences."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'

# Re-enter twice via a CLOEXEC slot, first O_PATH then readable.
PROBE = '''system
space vectors 24
string program "bin/probe"
string magic "/proc/self/fd/77"
string scratch "bin/scratch"
space script 8
string nextA "A"
string nextB "B"
string passed "PROCFD PASS"
machine .text
machine .globl _start
machine _start:
machine mov %rsp, %rdi
machine call probe
machine mov %eax, %edi
machine mov $60, %eax
machine syscall
machine ud2
machine fk_6_raw:
machine mov %rdi, %rax
machine mov %rsi, %rdi
machine mov %rdx, %rsi
machine mov %rcx, %rdx
machine mov %r8, %r10
machine mov %r9, %r8
machine xor %r9d, %r9d
machine syscall
machine ret

proc install name flags
local fd r
fd = call raw 2 name flags 0 0 0
if fd >= 77 goto fail
r = call raw 292 fd 77 524288 0 0
if r != 77 goto fail
r = call raw 3 fd 0 0 0 0
return r
fail:
return 1
end

proc probe stack
local a name path count p fd r bad cwd
cwd = 0 -% 100
a = addr vectors
name = addr program
path = addr magic
store64 a name
store64 a 0 16
count = load64 stack
if count == 1 goto start
if count != 2 goto fail
bad = 0 -% 9
r = call raw 72 77 1 0 0 0
if r != bad goto fail
p = load64 stack 16
count = load16 p
if count == 66 goto done
if count != 65 goto fail
r = call install name 0
if r != 0 goto fail
p = addr nextB
store64 a p 8
r = call raw 322 9999 path a 0 0
return 2
start:
p = addr nextA
store64 a p 8
p = addr scratch
fd = call raw 2 p 193 448 0 0
if fd >= 77 goto fail
r = addr script
store64 r 0x0a6578656f6e2123
r = call raw 1 fd r 8 0 0
if r != 8 goto fail
r = call raw 3 fd 0 0 0 0
if r != 0 goto fail
r = call install p 0x200000
if r != 0 goto fail
# Linux cannot find the interpreter (ENOENT), even after unlink.
# Guest refuses script handles and detached nodes with EOPNOTSUPP.
bad = 0 -% EXPECTED
r = call raw 59 path a 0 0 0
if r != bad goto scriptError
r = call raw 263 cwd p 0 0 0
if r != 0 goto fail
r = call raw 59 path a 0 0 0
if r != bad goto goneError
# A non-executable replacement would return EACCES if redirected.
fd = call raw 2 p 193 384 0 0
if fd >= 77 goto fail
r = call raw 3 fd 0 0 0 0
if r != 0 goto fail
r = call raw 322 9999 path a 0 0
if r != bad goto goneError
r = call install p 0x200000
if r != 0 goto fail
bad = 0 -% 13
r = call raw 59 path a 0 0 0
if r != bad goto fail
r = call install name 0x200000
if r != 0 goto fail
bad = 0 -% 40
r = call raw 322 9999 path a 0 256
if r != bad goto linkError
r = call raw 59 path a 0 0 0
return 3
fail:
return 4
scriptError:
return 5
goneError:
return 6
linkError:
return 7
done:
p = addr passed
r = call raw 1 1 p 11 0 0
return 0
end
'''


class ProcFdExec(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, timeout=timeout)

    def build(self, guest):
        (self.cwd / 'bin').mkdir()
        (self.cwd / 'Probe.form').write_text(PROBE.replace('EXPECTED', '95' if guest else '2'))
        # Unlinked userspace stimulus only, never kernel evidence.
        for cmd in [(FORM, '--assembly', 'Probe.form', 'probe.s', '--unverified'),
                    ('as', '--64', 'probe.s', '-o', 'probe.o'),
                    ('ld', '-static', '-o', 'bin/probe', 'probe.o')]:
            built = self.run_tool(*cmd)
            self.assertEqual(built.returncode, 0, built.stderr)

    def test_linux_reference(self):
        self.build(False)
        result = self.run_tool('./bin/probe')
        self.assertEqual((result.returncode, result.stdout), (0, b'PROCFD PASS'), result.stderr)

    def test_guest(self):
        self.build(True)
        result = self.run_tool(KERNEL, '--tcg', '--file', '/bin/probe', self.cwd / 'bin/probe',
                               '--', '/bin/probe')
        self.assertEqual((result.returncode, result.stdout), (0, b'PROCFD PASS'), result.stderr)

    def test_repinned_mutations(self):
        for src in HERE.glob('*.form'):
            shutil.copyfile(src, self.cwd / src.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Arguments.form'
        flow = self.cwd / 'ArgumentsFlow.form'
        code, plan = source.read_text(), flow.read_text()

        def check():
            return self.run_tool(FORM, '--proof-frame', source.name, frame)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        for before, after, term, changed in [
            ('tmp >= 256', 'tmp >= 255', 'lt i (lit 0x100)', 'lt i (lit 0xff)'),
            ('bits = flags & 256', 'bits = flags & 512',
             'eq (band flags (lit 0x100)) z\n', 'eq (band flags (lit 0x200)) z\n'),
            ('execBound tmp path 1', 'execBound dir path 1', 'bind i path one', 'bind dir path one'),
            ('execBound tmp path 1', 'execBound tmp path 0', 'bind i path one', 'bind i path z'),
            ('if fdBased == 2', 'if fdBased == 3', 'eq fd (lit 0x2)', 'eq fd (lit 0x3)'),
            ('magic != 0x2123', 'magic != 0x2124', 'eq magic (lit 0x2123)', 'eq magic (lit 0x2124)'),
            ('fdBased = 2', 'fdBased = 0', None, None),
        ]:
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                self.assertIn(before, code)
                source.write_text(code.replace(before, after, 1))
                claim = 'ArchFlow_execLocate'
                if term:
                    self.assertIn(term, plan)
                    flow.write_text(plan.replace(term, changed, 1))
                    claim = 'ExecRouteChecked'
                else:
                    flow.write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module Arguments [0-9a-f]{64}$',
                                         b'module Arguments ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {claim} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
