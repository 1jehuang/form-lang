"""Exec registration lifetime and coordinated Replace mutations."""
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

PROBE = '''system
space vectors 24
space registration 64
string missing "absent-exec-sequence"
string passed "EXEC RESET"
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

proc probe stack
local a p area r bad count
area = addr registration
area = area + 31
area = area & 0xffffffffffffffe0
r = call raw 324 8 0 0 0 0
bad = 0 -% 1
if r != bad goto fail
r = call raw 334 area 32 0 0x53053053 0
if r != 0 goto fail
count = load64 stack
if count == 2 goto done
if count != 1 goto fail
r = call raw 324 16 0 0 0 0
if r != 0 goto fail
a = addr vectors
p = load64 stack 8
store64 a p
store64 a p 8
p = addr missing
r = call raw 59 p a 0 0 0
bad = 0 -% 2
if r != bad goto fail
r = call raw 324 8 0 0 0 0
if r != 0 goto fail
r = call raw 334 area 32 0 0x53053053 0
bad = 0 -% 16
if r != bad goto fail
p = load64 stack 8
r = call raw 59 p a 0 0 0
fail:
return 1
done:
p = addr passed
r = call raw 1 1 p 10 0 0
return 0
end
'''


class ExecSequence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args):
        return subprocess.run(args, cwd=self.cwd, capture_output=True, timeout=45)

    def reference(self):
        (self.cwd / 'bin').mkdir()
        (self.cwd / 'Probe.form').write_text(PROBE)
        # Unlinked userspace stimulus only, never kernel evidence.
        for cmd in [(FORM, '--assembly', 'Probe.form', 'probe.s', '--unverified'),
                    ('as', '--64', 'probe.s', '-o', 'probe.o'),
                    ('ld', '-static', '-o', 'bin/probe', 'probe.o')]:
            built = self.run_tool(*cmd)
            self.assertEqual(built.returncode, 0, built.stderr)
        result = self.run_tool('./bin/probe')
        self.assertEqual((result.returncode, result.stdout), (0, b'EXEC RESET'), result.stderr)
        return result.stdout

    def test_linux_reference(self):
        self.reference()

    def test_guest(self):
        expected = self.reference()
        result = self.run_tool(KERNEL, '--tcg', '--file', '/bin/probe', self.cwd / 'bin/probe',
                               '--', '/bin/probe')
        self.assertEqual((result.returncode, result.stdout), (0, expected), result.stderr)

class ExecSequenceProof(unittest.TestCase):
    def test_repinned(self):
        for mod, flow, law, before, after, spec, change in (
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'call aioDrop ok',
             'call aioDrop leader', 'discard pid (fun', 'discard leader (fun'),
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'if ok != 1 goto rollback\n\n# Infallible',
             'if ok != 0 goto rollback\n\n# Infallible', 'eq built one', 'eq built zero'),
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'store64 self 0 456',
             'store64 leader 0 456', 'put self (lit 0x1c8)', 'put leader (lit 0x1c8)'),
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'store64 self 0 464',
             'store64 self 1 464', 'put self (lit 0x1d0) zero', 'put self (lit 0x1d0) one'),
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'store64 leader 0 1184',
             'store64 self 0 1184', 'put leader (lit 0x4a0)', 'put self (lit 0x4a0)'),
        ):
            with self.subTest(change=change), tempfile.TemporaryDirectory(
                    dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
                root = Path(tmp)
                for name in ('Architecture', mod, flow, 'Words', 'Frame', 'Samples',
                             'Logic', 'Charges', 'TaskFlow', 'RunQueue'):
                    shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
                frame = root / 'frame'

                def check():
                    return subprocess.run([FORM, '--proof-frame', mod + '.form', frame],
                                          cwd=root, capture_output=True, timeout=30)

                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                good = frame.read_bytes()
                for name, old, new in ((mod, before, after), (flow, spec, change)):
                    path = root / (name + '.form')
                    original = path.read_text()
                    self.assertIn(old, original)
                    path.write_text(original.replace(old, new, 1))
                stale = check()
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                profile = root / 'Architecture.form'
                profile.write_text(re.sub(rf'(?m)^module {mod} [0-9a-f]{{64}}$',
                                          f'module {mod} {digest[1].decode()}', profile.read_text()))
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration checked{law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
