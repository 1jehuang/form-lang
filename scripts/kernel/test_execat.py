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

# One static Form image, three replacements. Cwd deliberately differs from dirfd.
PROBE = '''system
space vectors 40
string folder "bin"
string program "probe"
string alias "alias"
string empty ""
string first "X"
string phaseA "A"
string phaseB "B"
string phaseC "C"
string marker "E=1"
string passed "EXECAT PASS"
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
local a e p dir fd name link blank bad r count stage value
a = addr vectors
e = a + 24
p = addr first
store64 a p
store64 a 0 16
p = addr marker
store64 e p
store64 e 0 8
name = addr program
link = addr alias
blank = addr empty
p = addr folder
dir = call raw 2 p 65536 0 0 0
if dir >= 4096 goto setup
fd = call raw 257 dir name 524288 0 0
if fd >= 4096 goto setup
count = load64 stack
if count == 1 goto start
if count != 2 goto vectorsBad
p = load64 stack 8
value = load16 p
if value != 88 goto vectorsBad
p = load64 stack 16
stage = load16 p
value = load64 stack 24
if value != 0 goto vectorsBad
p = load64 stack 32
if p == 0 goto vectorsBad
value = load32 p
if value != 0x313d45 goto vectorsBad
value = load64 stack 40
if value != 0 goto vectorsBad
if stage == 65 goto relative
if stage == 66 goto follow
if stage != 67 goto vectorsBad
p = addr passed
r = call raw 1 1 p 11 0 0
return 0
start:
r = call raw 266 name dir link 0 0
if r != 0 goto setup
p = addr phaseA
store64 a p 8
bad = 0 -% 22
r = call raw 322 fd blank a e 4097
if r != bad goto flagError
bad = 0 -% 2
r = call raw 322 fd blank a e 0
if r != bad goto emptyError
bad = 0 -% 9
r = call raw 322 9999 blank a e 4096
if r != bad goto fdError
r = call raw 322 9999 name a e 0
if r != bad goto fdError
bad = 0 -% 20
r = call raw 322 fd name a e 0
if r != bad goto dirError
bad = 0 -% 40
r = call raw 322 dir link a e 256
if r != bad goto linkError
bad = 0 -% 14
r = call raw 322 dir 1 a e 0
if r != bad goto faultError
r = call raw 322 dir name 1 e 0
if r != bad goto faultError
r = call raw 322 dir name a 1 0
if r != bad goto faultError
r = call raw 322 fd blank a e 4352
return 10
relative:
p = addr phaseB
store64 a p 8
r = call raw 322 dir name a e 256
return 11
follow:
p = addr phaseC
store64 a p 8
r = call raw 322 dir link a e 0
return 12
setup:
return 1
vectorsBad:
return 2
flagError:
return 3
emptyError:
return 4
fdError:
return 5
dirError:
return 6
linkError:
return 7
faultError:
return 8
end
'''


class ExecAt(unittest.TestCase):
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
        self.assertEqual((result.returncode, result.stdout), (0, b'EXECAT PASS'), result.stderr)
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
        for module, mutations in [
            ('Replace', [
                ('replaceCall', 'env = load64 frame Frame_r10', 'env = load64 frame Frame_r8'),
                ('replaceCall', '0xffffeeff', '0xffffeeef'),
                ('replaceCall', 'path argv env dir flags', 'path env argv dir flags'),
            ]),
            ('Arguments', [
                ('execLocate', 'flags & 4096', 'flags & 2048'),
                ('execLocate', 'bits == 0xa000', 'bits == 0x9000'),
                ('execLocate', 'fsNoFollow dir src 0', 'fsNoFollow dir src 1'),
                ('execBound', 'kind != 0', 'kind != 1'),
                ('execBound', 'mode != 0x4000', 'mode != 0x8000'),
                ('execPin', 'found != node', 'found == node'),
                ('execArgs_ready', 'dir userPath path n flags', 'dir userPath path n dir'),
                ('both', 'found != node', 'found != found'),
                ('both', 'len >= 4096', 'len >= 4097'),
            ]),
        ]:
            def check():
                return self.run_tool(FORM, '--proof-frame', module + '.form', frame)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            source = self.cwd / (module + '.form')
            flow = self.cwd / (module + 'Flow.form')
            code, plan = source.read_text(), flow.read_text()
            for segment, before, after in mutations:
                with self.subTest(segment=segment, mutation=after):
                    profile.write_bytes(pinned)
                    self.assertEqual(code.count(before), 1)
                    source.write_text(code.replace(before, after))
                    claim = 'ArchFlow_' + segment
                    changed = plan
                    if segment == 'both':
                        claim = 'ExecPinChecked'
                        changed = (plan.replace('eq found node', 'eq found found') if 'found' in before
                                   else plan.replace('lt n (lit 0x1000)', 'lt n (lit 0x1001)', 1))
                        self.assertNotEqual(changed, plan)
                    flow.write_text(changed)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    tag = b'module ' + module.encode() + b' '
                    updated, count = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {claim} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            profile.write_bytes(pinned)
            source.write_text(code)
            flow.write_text(plan)


if __name__ == '__main__':
    unittest.main()
