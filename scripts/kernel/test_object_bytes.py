"""Static scalar object admission. Run from repo root. Never execute candidates."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


BASE = str(0xfedcba9876543210)
PROOF = 'machine proof rejected: scalar object'
INPUT = 'object input: '
TEXT = 64
FILL = ''.join(f'S L {i} {i}\n' for i in range(6, 27))
# Raw ISA coverage only, not a verified source. Register 20 selects RBP
# in direct mode. Both conditional and unconditional jumps go back/to end.
RAW = '''A 16
0 20 18446744073709551615 0
1 1 20 2
2 2 1 2
3 1 1 0
4 2 2 0
5 0 0 0
8 1 1 0
9 2 2 0
8 1 1 1
9 2 2 1
8 1 1 2
9 2 2 2
6 1 1 12
6 2 0 3
7 1 14 0
7 0 1 0
'''


def flip(data, offset):
    changed = bytearray(data)
    changed[offset] ^= 1
    return changed


class ObjectBytes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.env = dict(os.environ, TMPDIR=tmp.name)
        self.rows, self.obj = self.d/'leaf.rows', self.d/'leaf.o'

    def source(self, code):
        src = self.d/'Leaf.form'
        src.write_text(code)
        return src

    def emit(self, src, returns='void', *, unverified=False):
        flags = ['--unverified'] if unverified else []
        result = [] if returns == 'void' else ['--return', returns]
        for args, path in [(['--kind', 'form'], self.rows),
                           (['--object', 'leaf', '--base', BASE, *result], self.obj)]:
            subprocess.run(['./form', *flags, *args, src, path], check=True,
                           stdout=subprocess.DEVNULL, timeout=60, env=self.env)
        self.returns = returns
        self.wire, self.elf = self.rows.read_bytes(), self.obj.read_bytes()
        size = int.from_bytes(self.elf[-416:-408], 'little')  # .text sh_size
        self.end = TEXT + size
        self.check(None)

    def check(self, error=PROOF, *, byte=None, row=None, symbol='leaf', base=BASE, returns=None):
        self.obj.write_bytes(self.elf if byte is None else flip(self.elf, byte))
        self.rows.write_bytes(self.wire if row is None else flip(self.wire, row))
        p = subprocess.run(['bash', 'scripts/kernel/machine/check.sh', './form', 'object',
                            self.rows, self.obj, symbol, base, returns or self.returns],
                           capture_output=True, text=True, timeout=60, env=self.env)
        if error is None:
            expected = f'Form: checked scalar object leaf, {len(self.wire)//32} rows\n'
            self.assertEqual((p.returncode, p.stdout, p.stderr), (0, expected, ''))
        else:
            self.assertEqual((p.returncode, p.stdout), (1, ''), p.stderr)
            self.assertEqual(p.stderr.partition('\n')[0], error)

    def test_wrong_jump(self):
        # Even after bypassing the publisher pin in a private copy, a
        # well-typed swap of the JZ edges must break the row theorem.
        root = self.d/'machine'
        shutil.copytree('scripts/kernel/machine', root)
        self.emit('examples/double.form', '2')
        src = root/'ObjectControl.form'
        text = src.read_text()
        self.assertEqual(text.count('zf W target pc'), 1)
        src.write_text(text.replace('zf W target pc', 'zf W pc target'))
        p = subprocess.run(['bash', root/'check.sh', './form', 'object', self.rows,
                            self.obj, 'leaf', BASE, '2'], capture_output=True,
                           text=True, timeout=60, env=self.env)
        self.assertEqual((p.returncode, p.stdout), (1, ''), p.stderr)
        self.assertIn('declaration ocReg failed type checking', p.stderr)

    def test_double(self):
        self.emit('examples/double.form', '2')
        self.assertEqual(self.elf[TEXT+20:TEXT+24], bytes.fromhex('48 8d 14 37'))
        for label, offset in [('push rbp', TEXT+1), ('add operand', TEXT+23),
                              ('result move', self.end-12), ('ret', self.end-1)]:
            with self.subTest(label=label):
                self.check(byte=offset)
        self.check(row=8)  # change destination, still a valid register
        self.check(returns='3')
        self.check(base='0xfedcba9876543211')
        self.check(INPUT+'invalid ELF byte at 0', byte=0)
        self.check(INPUT+'invalid ISA register', row=9)
        self.check(INPUT+f'invalid ELF string at {self.elf.index(b"leaf")}', symbol='deaf')

    def test_kernel_invoke(self):
        self.emit('FormLang/KernelInvoke.form', '4,5')
        self.check(returns='5,4')

    def test_verified_spill(self):
        self.emit(self.source(FILL+'P 26 26 2\ntheorem result : out26 = in2 + 26 by affine\n'), '26')
        self.assertEqual(self.elf[TEXT], 0x31)
        self.check(byte=TEXT+46+13)  # first literal store's slot displacement

    def test_unverified_direct(self):
        self.emit(self.source(RAW), '1,2', unverified=True)
        self.assertEqual(self.elf[TEXT], 0x53)
        self.check(row=23)  # most significant literal byte
        # Last four instructions: two test/jz pairs, two jmp, then ABI exit.
        for distance in (23, 14, 9, 4):
            disp = self.end-17-distance
            with self.subTest(distance=distance):
                self.assertEqual(self.elf[disp-1], 0x84 if distance > 9 else 0xe9)
                self.check(byte=disp)
        self.check(row=15*32+16)  # end -> self
        self.check(INPUT+'branch outside body', row=12*32+24)

    def test_unverified_spill(self):
        self.emit(self.source(FILL+RAW), unverified=True)
        self.assertEqual(self.elf[TEXT], 0x31)
        self.check(row=len(self.wire)-8*32)  # subword load -> store


if __name__ == '__main__':
    unittest.main()
