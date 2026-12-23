"""Compare --cost with verified native artifacts, without executing guest code."""
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from form_objects import ROOT, with_image_claim


class NativeCost(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def invoke(self, *args):
        return subprocess.run([compiler, *args], cwd=self.work, text=True, capture_output=True)

    def artifact(self, source, *options):
        cost = self.invoke('--cost', *options, source)
        self.assertEqual(cost.returncode, 0, cost.stderr)
        output = self.work / 'native'
        build = self.invoke(*options, source, output)
        self.assertEqual(build.returncode, 0, build.stderr)
        return cost.stdout, output

    def fixture(self, rows):
        source = self.work / 'fixture.form'
        text = f'A {len(rows)}\n' + '\n'.join(' '.join(map(str, r)) for r in rows)
        image = b''.join(struct.pack('<4Q', *r) for r in rows)
        source.write_text(with_image_claim(text, image))
        return source

    def wide(self):
        # Saturating SUB, word load/store, then branch over a single jump.
        return self.fixture([(2, 1, 0, 1), (3, 1, 0, 0), (4, 0, 1, 0),
                             (6, 0, 0, 2), (7, 0, 1, 0)])

    def paths(self, report, count, reads, writes, size, skipped=0):
        self.assertIn(f' text_bytes={size}\n' if 'stack_bytes=' not in report
                      else f' text_bytes={size} ', report)
        expected = [(count, reads, writes, size)]
        if skipped:
            expected.append((count - 1, reads, writes, size - skipped))
        paths = re.findall(r'native_instructions=(\d+) native_read_bytes=(\d+) '
                           r'native_write_bytes=(\d+) executed_code_bytes=(\d+)', report)
        self.assertCountEqual([tuple(map(int, p)) for p in paths], expected, report)

    def x86(self, source, homes, returns, branch=False):
        report, obj = self.artifact(source, '--object', 'leaf', '--return', returns,
                                    '--homes', homes)
        stack = homes == 'stack'
        self.assertIn('target=x86-64-' + ('stack' if stack else 'direct'), report)
        asm = subprocess.check_output(['objdump', '-d', '-Mintel', '--insn-width=16', obj],
                                      text=True)
        count = size = reads = writes = depth = peak = sr = sw = jump = 0
        for line in asm.splitlines():
            if not re.match(r'^\s*[0-9a-f]+:', line):
                continue
            _, raw, instruction = line.split('\t')
            length = len(bytes.fromhex(raw))
            size += length
            count += 1
            op = instruction.split()[0]
            if op == 'push':
                depth += 8
                peak = max(peak, depth)
                sw += 8
            elif op in ('pop', 'ret'):
                sr += 8
            elif op == 'jmp':
                jump = length
            elif 'PTR' in instruction and op != 'lea':
                width = {'BYTE': 1, 'WORD': 2, 'DWORD': 4, 'QWORD': 8}[
                    instruction.split(' PTR')[0].replace(',', ' ').split()[-1]]
                slot = '[r11' in instruction
                if op == 'mov' and '[' in instruction.split(',')[0]:
                    if slot:
                        sw += width
                    else:
                        writes += width
                elif slot:
                    sr += width
                else:
                    reads += width
        self.assertEqual(bool(jump), branch)
        self.assertIn(f'stack_bytes={peak}\n', report)
        self.assertEqual(report.count(f'stack_read_bytes={sr} stack_write_bytes={sw}\n'),
                         2 if branch else 1)
        # Spills are the slot traffic of the body, not the frame pushes,
        # final result reloads or the caller's return address.
        r = sr - 8 - 8 * len(returns.split(',')) if stack else 0
        w = sw - peak if stack else 0
        self.assertEqual(report.count(f'spill_read_bytes={r} spill_write_bytes={w}\n'),
                         2 if branch else 1)
        self.paths(report, count, reads + sr, writes + sw, size, jump)

    def test_objects(self):
        for homes in ('0:rdi,1:rsi', 'stack'):
            with self.subTest(homes=homes):
                self.x86(self.wide(), homes, '0,1', branch=True)
                for tag in range(3):
                    source = self.fixture([(8, 1, 0, tag), (9, 0, 1, tag)])
                    self.x86(source, homes, '1')

    def test_leaf(self):
        for homes in ('6:rax,7:r10', 'stack'):
            self.x86(ROOT / 'FormLang/ProgramLeaf.form', homes, '6')

    def test_rv64(self):
        report, elf = self.artifact(self.wide(), '--kind', 'elf')
        self.assertIn('target=rv64-payload+ecall', report)
        data = elf.read_bytes()
        self.assertEqual(data[:4], b'\x7fELF')
        payload = data[4096 + 16384:]  # Exclude ELF padding and boot stub.
        words = [w for w, in struct.iter_unpack('<I', payload)]
        self.assertEqual(words[-1], 0x73)
        self.assertTrue(all(w & 3 == 3 for w in words))
        self.assertEqual(words[-2] & 127, 0x6f)  # JAL skipped on zero
        loads = sum(w & 127 == 3 for w in words)
        stores = sum(w & 127 == 35 for w in words)
        self.assertEqual((loads, stores), (1, 1))
        self.paths(report, len(words), loads * 8, stores * 8, len(payload), 4)

    def test_bad_home(self):
        run = self.invoke('--cost', '--object', 'leaf', '--homes', '0:rax', self.wide())
        self.assertNotEqual(run.returncode, 0)
        self.assertIn('invalid register placement', run.stderr)
        self.assertNotIn('native_instructions=', run.stdout)


if __name__ == '__main__':
    compiler = Path(sys.argv.pop(1)).resolve() if len(sys.argv) > 1 else ROOT / 'form'
    unittest.main()
