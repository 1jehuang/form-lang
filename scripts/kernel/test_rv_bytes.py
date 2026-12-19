"""Static scalar RV64 admission. Run from repo root. Never execute candidates."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


MACHINE = Path('scripts/kernel/machine')
PROOF = 'machine proof rejected: scalar RV64'
INPUT = 'RV input: '
TEXT = 20480
# Unverified source for ISA coverage only. Both branch forms go back and to end.
RAW = """A 12
0 26 18446744073709551615 0
0 1 18364758544493064720 0
1 1 1 26
2 26 1 26
3 1 1 0
4 26 26 0
5 0 0 0
6 1 0 2
6 26 1 8
6 1 0 3
7 1 10 0
7 0 1 0
"""


def flip(data, offset, mask=1):
    changed = bytearray(data)
    changed[offset] ^= mask
    return changed


class RVBytes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.env = dict(os.environ, TMPDIR=tmp.name)
        self.rows, self.obj = self.d/'leaf.rows', self.d/'leaf.elf'

    def emit(self, src, *, unverified=False):
        flags = ['--unverified'] if unverified else []
        for kind, path in [('form', self.rows), ('elf', self.obj)]:
            subprocess.run(['./form', *flags, '--kind', kind, src, path], check=True,
                           stdout=subprocess.DEVNULL, timeout=60, env=self.env)
        self.wire, self.elf = self.rows.read_bytes(), self.obj.read_bytes()
        self.check(None)

    def check(self, error=PROOF, *, wire=None, elf=None, machine=MACHINE):
        self.rows.write_bytes(self.wire if wire is None else wire)
        self.obj.write_bytes(self.elf if elf is None else elf)
        p = subprocess.run(['bash', machine/'check.sh', './form', 'rv64', self.rows, self.obj],
                           capture_output=True, text=True, timeout=60, env=self.env)
        if error is None:
            expected = f'Form: checked scalar RV64, {len(self.wire)//32} rows\n'
            self.assertEqual((p.returncode, p.stdout, p.stderr), (0, expected, ''))
        else:
            self.assertEqual((p.returncode, p.stdout), (1, ''), p.stderr)
            self.assertEqual(p.stderr.partition('\n')[0], error)
        return p.stderr

    def test_reset(self):
        self.emit('FormLang/KernelReset.form')
        for word in (0, 1024, 1536, 4112):
            self.check(INPUT+f'scalar ELF mismatch at word {word}', elf=flip(self.elf, word*4))
        self.check(INPUT+'missing terminal ECALL', elf=flip(self.elf, -4))
        self.check(INPUT+'invalid scalar ELF size', elf=self.elf[:-1])
        self.check(INPUT+'invalid scalar program length', wire=self.wire[:-1])

    def test_cross_range(self):
        # One branch crosses the partition in each direction. The
        # reference is still a static fixture, not verified source.
        src = self.d/'Across.form'
        src.write_text('A 50\n7 0 49 0\n' + '5 0 0 0\n'*48 + '7 1 49 0\n')
        self.emit(src, unverified=True)
        # Both changed destinations are legal row numbers, but no longer
        # agree with the signed byte offsets in the respective ranges.
        self.check(wire=flip(self.wire, 16))
        self.check(wire=flip(self.wire, 49*32+16))

    def test_unverified_scalar(self):
        src = self.d/'Raw.form'
        src.write_text(RAW)
        self.emit(src, unverified=True)
        self.check(INPUT+'invalid ISA register', wire=flip(self.wire, 8))
        self.check(INPUT+'branch outside body', wire=flip(self.wire, 8*32+24))
        self.check(wire=flip(self.wire, 23))  # high literal byte
        self.check(wire=flip(self.wire, 2*32+8))  # legal destination
        self.check(elf=flip(self.elf, TEXT+3))  # immediate
        # Last six words before ECALL: SFENCE.VMA, three BEQs and two JALs.
        self.assertEqual(self.elf[-28:-24], bytes.fromhex('73000012'))
        self.check(elf=flip(self.elf, -28))
        for offset in range(-24, -4, 4):
            with self.subTest(offset=offset):
                self.check(elf=flip(self.elf, offset+3, 128))  # displacement sign

        # Change only the decoder's SFENCE.VMA encoding, not its proof.
        root = self.d/MACHINE
        root.mkdir(parents=True)
        for pattern in ('*.form', '*.awk', 'check.sh'):
            for path in MACHINE.glob(pattern):
                shutil.copy(path, root)
        (self.d/'bootstrap').mkdir()
        shutil.copy('bootstrap/host.txt', self.d/'bootstrap')
        isa = root/'RvIsa.form'
        text = isa.read_text()
        rule = 'RVInsn (x4 b73 b00 b00 b12) rvDo_fence'
        self.assertEqual(text.count(rule), 1)
        isa.write_text(text.replace(rule, rule.replace('b12', 'b13')))
        self.assertIn('declaration rvFenceChecked failed type checking', self.check(machine=root))


if __name__ == '__main__':
    unittest.main()
