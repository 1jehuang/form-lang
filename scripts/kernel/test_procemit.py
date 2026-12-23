"""Native Sys body tests and repinned proof regressions, no guest."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
HOST = '''system
space hdr 32
space arena 131074
space source 131074
machine .text
machine .globl _start
machine _start:
machine call probe
machine mov %eax, %edi
machine jmp finish
machine fk_0_fail:
machine mov $1, %edi
machine finish:
machine mov $60, %eax
machine syscall
machine ud2
machine fk_3_kCopy:
machine mov %rdx, %rcx
machine rep movsb
machine xor %eax, %eax
machine ret
machine fk_2_dump:
machine mov %rsi, %rdx
machine mov %rdi, %rsi
machine mov $1, %edi
machine mov $1, %eax
machine syscall
machine ret
'''

LIMITS = '''
proc probe
local h b s p r n
h = addr hdr
b = addr arena
s = addr source
store8 b 91
b = b + 1
store64 h b
store64 h 17 16
store64 h 19 24
p = b + 131072
store8 p 93
p = s
fill:
store8 p 65
p = p + 1
n = p - s
if n < 131073 goto fill
r = call procText h s
if r != 0 goto bad
p = s + 131072
store8 p 0
r = call procText h s
if r != 1 goto bad
r = call procByte h 88
if r != 0 goto bad
r = call procBytes h 0 0
if r != 1 goto bad
r = call procBytes h s 0xffffffffffffffff
if r != 0 goto bad
n = load64 h 8
if n != 131072 goto bad
store64 h 131071 8
r = call procNumber h 10
if r != 0 goto bad
r = call procHex h 1
if r != 0 goto bad
r = call procBytes h 0 1
if r != 0 goto bad
n = load64 h 8
if n != 131071 goto bad
p = b + 131071
r = load8 p
if r != 65 goto bad
r = call procByte h 90
if r != 1 goto bad
n = load64 h 8
if n != 131072 goto bad
store64 h 131073 8
r = call procBytes h s 0
if r != 0 goto bad
r = call procByte h 90
if r != 0 goto bad
n = load64 h 8
if n != 131073 goto bad
store64 h 0 8
store64 h 0
r = call procByte h 1
if r != 0 goto bad
r = call procText h s
if r != 0 goto bad
store64 h b
p = addr arena
r = load8 p
if r != 91 goto bad
p = b + 131072
r = load8 p
if r != 93 goto bad
p = b + 131070
r = call dump p 2
if r != 2 goto bad
'''

END = '''
r = load64 h 16
if r != 17 goto bad
r = load64 h 24
if r != 19 goto bad
n = load64 h 8
r = call dump b n
if r != n goto bad
return 0
bad:
return 1
end
'''


class ProcEmit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_native(self):
        body = (HERE / 'ProcEmit.form').read_text().split('system implements Architecture')[1]
        source = HOST + body + LIMITS
        expected = 'AZ'
        for value in (0, 1, 9, 10, 15, 16, 99, 100, 0xabcdef, 2**32 - 1,
                      2**32, 2**63, 10**19, 2**64 - 1):
            for proc, digits in [('procNumber', str(value)), ('procHex', f'{value:08x}')]:
                source += f'r = call {proc} h {hex(value)}\nif r != 1 goto bad\n'
                expected += digits
        (self.root / 'Probe.form').write_text(source + END)
        exe = self.root / 'probe'
        subprocess.run([FORM, '--assembly', '--unverified', 'Probe.form', 'probe.s'], cwd=self.root,
                       check=True, timeout=30)
        subprocess.run(['as', 'probe.s', '-o', 'probe.o'], cwd=self.root, check=True)
        subprocess.run(['ld', 'probe.o', '-o', exe], cwd=self.root, check=True)
        self.assertEqual(subprocess.check_output([exe], timeout=10), expected.encode())

    def test_repinned(self):
        for name in ('Architecture', 'Words', 'ProcEmit', 'ProcEmitFlow', 'ProcEmitLaw'):
            shutil.copy(HERE / (name + '.form'), self.root)
        profile = self.root / 'Architecture.form'
        pinned = profile.read_text()
        frame = self.root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'ProcEmit.form', frame],
                                  cwd=self.root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for old, new, flow, replacement, declaration in (
            ('n > room', 'n > len', 'lt (sat cap len) n', 'lt len n', 'EmitSpan'),
            ('len = len + n', 'len = len + 1', 'plus len n', 'plus len one', 'EmitSpan'),
            ('len >= 131072', 'len >= 131073', 'lt len (lit 0x20000)',
             'lt len (lit 0x20001)', 'EmitSingle'),
            ('store8 dst byte', 'store8 dst len', 'z byte\n', 'z len\n', 'EmitSingle'),
            ('if n >= 131072', 'if n > 131072', '', '', 'ArchFlow_procText_scan'),
            ('value % 10', 'value % 11', '', '', 'ArchFlow_procNumber_digit'),
            ('n < 8', 'n < 7', '', '', 'ArchFlow_procHex_digit'),
        ):
            with self.subTest(change=new):
                profile.write_text(pinned)
                for name, before, after in [('ProcEmit', old, new), ('ProcEmitFlow', flow, replacement)]:
                    path = HERE / (name + '.form')
                    source = path.read_text()
                    if before:
                        self.assertEqual(source.count(before), 1)
                        source = source.replace(before, after)
                    (self.root / path.name).write_text(source)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(r'(?m)^module ProcEmit [0-9a-f]{64}$',
                                         'module ProcEmit ' + digest[1].decode(), pinned)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr.decode(), f'declaration {declaration} failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
