#!/usr/bin/env python3
"""Compile ordinary .form sources, then boot their RVV payloads on QEMU virt."""
import importlib
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile
import unittest

from rv64_guest import halted

native = importlib.import_module('native-build')
ROOT = Path(__file__).resolve().parents[1]
COMPILER = ROOT / 'bootstrap/native.elf'
MASK = (1 << 64) - 1


def encoded(n):
    value = 'z'
    for bit in f'{n:b}'.lstrip('0'):
        value = f"({'odd' if bit == '1' else 'even'} {value})"
    return value


def proof(atom, rows):
    """Construct a closed, independent expected term for an exact quote."""
    fields = 'W -> ' * len(rows[0]) + 'I -> I'
    value = 'nil'
    for row in reversed(rows):
        value = f"(row {' '.join(map(encoded, row))} {value})"
    return f'''def Fold : Type4 := forall (W : Type2) (I : Type3),
  (W -> W) -> (W -> W) -> W -> ({fields}) -> I -> I
def expected : Fold := fun (W : Type2) (I : Type3)
  (even : W -> W) (odd : W -> W) (z : W) (row : {fields}) (nil : I) => {value}
theorem exact_code : forall (P : Fold -> Prop), P expected -> P @{atom}
  by term fun (P : Fold -> Prop) (h : P expected) => h
'''


class Simd(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.source = self.root / 'test.form'
        self.out = self.root / 'out'

    def build(self, source, kind='elf', *, reference=False, reject=None):
        self.source.write_text(source)
        self.out.write_bytes(b'prior')
        # These backend fixtures lack a register-level proof, even when checking quoted bytes.
        args = [ROOT/'form', '--unverified'] if not reference else [ROOT/'scripts/native-build.py', '--rv64-seed', COMPILER, '--unverified']
        result = subprocess.run([*args, self.source, self.out, '--kind', kind],
                                timeout=60, capture_output=True, text=True)
        if reject:
            self.assertEqual(result.returncode, 1, result)
            self.assertIn(reject, result.stderr)
            self.assertEqual(self.out.read_bytes(), b'prior')
        else:
            self.assertEqual(result.returncode, 0, result)
            return self.out.read_bytes()

    def execute(self, source, start, expected, widths=(128, 256)):
        self.build(source)
        for width in widths:
            with self.subTest(vlen=width), tempfile.TemporaryDirectory(dir=self.root) as tmp:
                cpu = f'rv64,v=true,vlen={width},elen=64'
                with halted(self.out, Path(tmp), ['-cpu', cpu]) as dump:
                    addr = (0x80100000 if start < 0x40000 else 0x82000000) + 8*start
                    data = dump(addr, 8*len(expected), 'lanes')
                self.assertEqual(struct.unpack(f'<{len(expected)}Q', data), tuple(expected))

    def test_loop_and_relocation(self):
        source = (ROOT/'examples/simd.form').read_text()
        self.execute(source, 32, list(range(11, 82, 10)), (128, 256, 512))
        images = {}
        for kind, seed_kind in (('elf', 'elf'), ('rows', 'form'), ('serialized', 'serialized')):
            images[kind] = self.build(source, kind)
            self.assertEqual(self.build(source, seed_kind, reference=True), images[kind])
        rows = list(struct.iter_unpack('<4Q', images['rows']))
        self.assertEqual(rows[0], (16, 3, 0, 0))
        self.assertNotIn(5, [row[0] for row in rows])
        self.assertEqual(rows[-1], (7, 1, 13, 0))
        self.assertEqual(images['serialized'], struct.pack('<2Q', 4, len(rows)) + images['rows'])
        # Jump over an eight-slot operation, then jump to the terminal ecall.
        self.execute('registers x\nvectors v\nx = 0\nv = 7\nif x == 0 goto save\n'
                     'v = [x]\nsave:\n[32] = v\ngoto done\n[32] = x\ndone:\n', 32, [7]*4)

    def test_full_width_lanes(self):
        rng = random.Random(20261215)
        header = 'registers scalar\nvectors ' + ' '.join(f'v{i}' for i in range(16))
        ops = {'+': int.__add__, '-': int.__sub__, '*': int.__mul__, '&': int.__and__,
               '|': int.__or__, '^': int.__xor__, '<<': lambda x,y: x << (y & 63),
               '>>': lambda x,y: x >> (y & 63)}
        lines = [header, '[32] = v15', 'scalar = 99', 'v15 = scalar', '[36] = v15']
        expected = [0]*4 + [99]*4
        for sample in range(5):
            args = [0, MASK, 1 << 63, 5, 1, 63, 64, 129] if not sample else [rng.getrandbits(64) for _ in range(8)]
            lines.extend(f'[{17+i}] = {x}' for i,x in enumerate(args))
            lines += ['v0 = [17]', 'v1 = [21]', 'v15 = v0', 'v15 = ~v15',
                      f'[{32+len(expected)}] = v15']
            expected.extend(MASK ^ x for x in args[:4])
            for op, fn in ops.items():
                lines += [f'v15 = v0 {op} v1', f'[{32+len(expected)}] = v15']
                expected.extend(fn(x, y) & MASK for x, y in zip(args[:4], args[4:]))
        lines += ['v0 = v1 - v0', 'v0 = v0 + v0', f'[{32+len(expected)}] = v0']
        expected.extend((y-x)*2 & MASK for x,y in zip(args[:4], args[4:]))
        self.execute('\n'.join(lines), 32, expected, (128, 512))

    def test_ram_edges(self):
        for p in (0, 4092, 4608, 262142, 16777212):
            # 262142 crosses the small-page to superpage mapping boundary.
            with self.subTest(address=p):
                self.execute(f'registers p\nvectors a b\np = {p}\na = 25\n[p] = a\n'
                             f'b = [{p}]\n[32] = b\n', 32, [25]*4, (128,))
        for p in (4093, 4096, 4607, 16777213, MASK):
            for access in ('[p] = a', 'a = [p]'):
                with self.subTest(address=p, access=access):
                    prefix = 'registers p\nvectors a\n'
                    self.build(prefix + access.replace('p', str(p)), reject='native assembler rejected')
                    self.build(prefix + f'p = {p}\n' + access)
                    with tempfile.TemporaryDirectory(dir=self.root) as tmp:
                        with self.assertRaisesRegex(RuntimeError, 'guest faulted'):
                            with halted(self.out, Path(tmp), ['-cpu','rv64,v=true,vlen=128']):
                                self.fail('bad dynamic transfer was admitted')
                        self.assertIn(b'FAULT mcause=3 ', (Path(tmp)/'serial').read_bytes())

    def test_type_errors(self):
        prefix = 'registers x\nvectors a b\n'
        for bad in ('', 'x = a', 'a = b + x', 'a = 1 + 2', 'a = a + b + a', 'a = ~x',
                    'a = a < < b', 'a = a >> x', 'a = [b]', '[x] = a + b',
                    'if a == b goto done\ndone:', 'a = unknown', 'vectors c\na = c'):
            self.build(prefix + bad, reject='native assembler rejected')
        for names in ('', 'a a', 'x', 'if', ' '.join(f'v{i}' for i in range(17))):
            self.build(f'registers x\nvectors {names}\nx=1', reject='native assembler rejected')
        self.build(prefix + 'a = 1\ntheorem bogus : out0 = in0 by affine', reject='affine requires')
        # The declaration keyword is contextual, not a new reserved name.
        self.assertEqual(self.build('registers vectors\nvectors = 1'), self.build('L 0 1'))
        self.build('registers x\nvectors:\nx = 1')

    def test_exact_quotes(self):
        # Independent LLVM MC words (.option norvc), including vmv.v.i and
        # vadd.vv v0,v0,v0. A proof must not see the reservation fences.
        program = 'registers\nvectors a\na = a + a\n'
        payload = bytes.fromhex('13020020 73200210 577292cd 1302c2ff 63040200 73001000 '
                                'b7000001 9380d0ff 37110000 1301d1ff 5730005e 57000002 73000000')
        self.assertEqual(self.build(program)[0x5000:], payload)
        for atom, rows in [('image', [(16, 1, 0, 0), (22, 0, 0, 0)]),
                           ('payload', [(byte,) for byte in payload])]:
            text = program + proof(atom, rows)
            for ref in (False, True):
                self.assertEqual(self.build(text, reference=ref)[0x5000:], payload)
                self.build(text.replace('a + a', 'a - a'), reference=ref,
                           reject='exact_code failed type checking')

    def test_internal_spans(self):
        # The lowerer must not accept a missing scalar expansion, bad home,
        # mid-reservation target or a relocation that moves a patch site.
        kernel = native.kernel('simd', COMPILER, self.root)
        def invoke(row, words, table):
            data = [4, 48, 12 + len(words), 16, 1, 0, 0] + [5,0,0,0]*11 + row
            data += [0x12000073]*11 + words + [0x73] + table
            return native.stage(kernel, struct.pack(f'<{len(data)}Q', *data), None,
                                65536 + 241664, start=8500000)
        table = list(range(5248000, 5248013))
        self.assertEqual(invoke([0,0,1,0], [0x100293], table), (8,0,21))
        for row, words, offsets in [([0,27,1,0], [], table), ([0,27,1,0], [0x100293], table),
                                    ([0,0,1,0], [], table), ([7,1,1,0], [0xffdff06f], table),
                                    ([0,0,1,0], [0x100293], [0]+table[1:])]:
            self.assertEqual(invoke(row, words, offsets), (0,0,0))


if __name__ == '__main__':
    unittest.main()
