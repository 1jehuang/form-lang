"""Execveat admission, native Linux reference and guest comparison."""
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

# Static image re-enters with old fd encoded in argv.
PROBE = '''system
space vectors 40
string folder "bin"
string program "probe"
string alias "alias"
string empty ""
string plain "plain"
space encoded 8
string passed "HANDLE PASS"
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
local a p dir fd name link blank bad r count other
count = load64 stack
if count == 2 goto replaced
if count != 1 goto failed
a = addr vectors
name = addr program
store64 a name
p = addr encoded
store64 a p 8
store64 a 0 16
blank = addr empty
p = addr folder
dir = call raw 2 p 65536 0 0 0
if dir >= 4096 goto failed
fd = call raw 257 dir name 0x280000 0 0
if fd >= 128 goto failed
p = addr encoded
r = fd + 64
store64 p r
bad = 0 -% 13
r = call raw 322 dir blank a 0 4096
if r != bad goto failed
p = addr plain
other = call raw 257 dir p 65 384 0
if other >= 4096 goto failed
r = call raw 3 other 0 0 0 0
if r != 0 goto failed
other = call raw 257 dir p 0x200000 0 0
if other >= 4096 goto failed
r = call raw 322 other blank a 0 4096
if r != bad goto failed
link = addr alias
r = call raw 266 name dir link 0 0
if r != 0 goto failed
other = call raw 257 dir link 0x220000 0 0
if other >= 4096 goto failed
bad = 0 -% 40
r = call raw 322 other blank a 0 4096
if r != bad goto failed
r = call raw 322 other blank a 0 4352
if r != bad goto failed
bad = 0 -% 2
r = call raw 322 fd blank a 0 0
if r != bad goto failed
r = call raw 322 fd blank a 0 4096
failed:
return 1
replaced:
p = load64 stack 16
fd = load8 p
if fd < 64 goto failed
fd = fd - 64
bad = 0 -% 9
r = call raw 72 fd 1 0 0 0
if r != bad goto failed
p = addr passed
r = call raw 1 1 p 11 0 0
return 0
end
'''


class ExecHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, timeout=timeout)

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
        self.assertEqual((result.returncode, result.stdout), (0, b'HANDLE PASS'), result.stderr)
        return result.stdout

    def test_linux_reference(self):
        self.reference()

    def test_guest(self):
        expected = self.reference()
        result = self.run_tool(KERNEL, '--tcg', '--file', '/bin/probe', self.cwd / 'bin/probe',
                               '--', '/bin/probe')
        self.assertEqual((result.returncode, result.stdout), (0, expected), result.stderr)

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
        for guard, term, value, weakened in [
            ('kind == ', 'eq ty (lit ', '0xa000', '0xb000'),
            ('kind != ', 'eq ty (lit ', '32768', '16384'),
            ('mode = mode & ', 'band mode (lit ', '0x49', '0x1ff'),
            ('kind = load64 desc ', 'read64 desc (lit ', '24', '16'),
        ]:
            with self.subTest(guard=guard):
                profile.write_bytes(pinned)
                source.write_text(code.replace(guard + value, guard + weakened, 1))
                original = term + hex(int(value, 0))
                changed = term + hex(int(weakened, 0))
                self.assertEqual(plan.split("def PEL")[0].count(original), 1)
                flow.write_text(plan.replace(original, changed, 1))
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
                                 b'declaration ExecHandleChecked failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
