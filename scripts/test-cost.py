#!/usr/bin/env python3
"""Static work queries: real admission, per-opcode Form equalities and symbolic paths."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from form_objects import ROOT, with_image_claim

LIB = ROOT / 'FormLang'
BILL = re.compile(r'^  instructions=(\d+) loads=(\d+) stores=(\d+) branches=(\d+) flushes=(\d+) ', re.M)
ONE = (0, 1, 1, 0)
TEST = (6, 0, 0, 3)
DEC = (2, 0, 0, 1)
BACK = (7, 1, 2, 0)


def copy_deps(work, name):
    dst = work / (name + '.form')
    if not dst.exists():
        shutil.copyfile(LIB / dst.name, dst)
        for dep in re.findall(r'^import (\w+)$', dst.read_text(), re.M):
            copy_deps(work, dep)
    return dst


def binary(n):
    result = 'nz'
    for bit in bin(n)[2:] if n else '':
        result = f'(n{bit} {result})'
    return result


class StaticCost(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.source = self.work / 'Sample.form'

    def invoke(self, *args, reject=None):
        run = subprocess.run([compiler, *args], cwd=self.work, env={}, capture_output=True,
                             text=True, timeout=120)
        self.assertEqual(run.returncode, 0 if reject is None else 1,
                         (args, run.stdout[-300:], run.stderr[-300:]))
        if reject is not None:
            self.assertIn(reject, run.stderr + run.stdout)
            self.assertNotIn('instructions=', run.stdout)
            self.assertNotIn('Form work', run.stdout)
        return run.stdout

    def report(self, rows, text=None, options=(), reject=None):
        if text is None:
            text = f'A {len(rows)}\n' + '\n'.join(' '.join(map(str, r)) for r in rows)
        raw = b''.join(struct.pack('<4Q', *row) for row in rows)
        self.source.write_text(with_image_claim(text, raw))
        return self.invoke('--cost', *options, self.source, reject=reject)

    def test_same_result_extra_work(self):
        # A fence leaves the full ProgState unchanged, but costs a row and
        # a flush. No change to the theorem or result function is necessary.
        copy_deps(self.work, 'ProgramResult')
        replace = 'A 2\n5 0 0 0\n1 2 0 1'
        for name, dst, fixed in [('ResultSum', 'result', False), ('ProgramSum', 'sum', True)]:
            original = (LIB / (name + '.form')).read_text()
            body = f'registers x y {dst}\n{dst} = x + y'
            self.assertIn(body, original)
            self.source.write_text(original)
            before = self.invoke('--cost', self.source)
            self.assertEqual(BILL.findall(before), [('1', '0', '0', '0', '0')])
            self.source.write_text(original.replace(body, replace))
            if fixed:
                self.invoke('--cost', self.source, reject='declaration sumCorrect failed type checking')
            else:
                after = self.invoke('--cost', self.source)
                self.assertEqual(BILL.findall(after), [('2', '0', '0', '0', '1')])

    def test_fees(self):
        # Convert the CLI's own printed components back into Form. Do not
        # copy the implementation's table into a second pricing oracle.
        def bill(rows, text=None):
            report = self.report(rows, text)
            values = {tuple(map(int, row)) for row in BILL.findall(report)}
            self.assertEqual(len(values), 1, report)
            return values.pop()

        prices = {op: bill([(op, 0, int(op == 7), int(op == 6))]) for op in range(10)}
        header = 'registers p\nvectors a b\n'
        setup = (16, 2, 0, 0)

        def without(total, prefix):
            return tuple(t - p for t, p in zip(total, prefix))

        prices[16] = without(bill([setup, (0, 0, 1, 0)], header + 'p = 1'), prices[0])
        statements = ['b = a', 'b = ~a', 'b = p', 'b = [p]', '[p] = b']
        statements += ['b = a ' + op + ' a' for op in '+ - * & | ^ << >>'.split()]
        for op, stmt in enumerate(statements, 17):
            prices[op] = without(bill([setup, (op, 1, 0, 0)], header + stmt), prices[16])
        self.assertEqual(set(prices), set(range(10)) | set(range(16, 30)))
        copy_deps(self.work, 'ProgramChargeLaws')
        names = ['zero', 'one', 'two', 'three', 'four']

        def check_prices(reject=None):
            lines = ['import ProgramChargeLaws']
            for op, fields in prices.items():
                self.assertTrue(all(0 <= f < len(names) for f in fields))
                value = '(mk ' + ' '.join(names[f] for f in fields) + ')'
                lines.append(f'theorem printed{op} : Eq Cost (pcFee {binary(op)}) {value} := eq_refl {value}')
            self.source.write_text('\n'.join(lines) + '\n')
            return self.invoke('--check', self.source, reject=reject)

        log = check_prices()
        for op in prices:
            self.assertIn(f'checked printed{op} by term', log)
        prices[20] = prices[3]  # price all four lanes as one read
        check_prices('declaration printed20 failed type checking')

    def test_widths(self):
        for tag in range(3):
            rows = [(8, 1, 0, tag), (9, 0, 1, tag)]
            report = self.report(rows)
            self.assertEqual(report, self.report(rows, options=('--kind', 'form')))
            width = 1 << tag
            self.assertIn(f'read_bytes={width} write_bytes={width}\n', report)
            self.assertIn(f'pc=0 read {width}B at byte r0', report)
            self.assertIn(f'pc=1 write {width}B at byte r0', report)
        report = self.report([(16, 2, 0, 0), (20, 0, 0, 0), (22, 1, 0, 0), (21, 1, 0, 0)],
                             'registers p\nvectors a b\na = [p]\nb = a + a\n[p] = b')
        self.assertIn('rows=4 scalar_registers=1 vector_groups=2', report)
        self.assertIn('instructions=4 loads=4 stores=4 branches=0 flushes=0 read_bytes=32 write_bytes=32', report)
        self.assertIn('pc=1 read 32B at word r0', report)
        self.assertIn('pc=3 write 32B at word r0', report)

    def test_branches(self):
        skip = (6, 0, 0, 2)
        load = (3, 1, 0, 0)
        report = self.report([(7, 0, 2, 0), load])
        self.assertIn('exact\n  instructions=1 loads=0 stores=0 branches=1', report)
        report = self.report([skip, load])
        self.assertIn('if input.r0 == 0\n  instructions=1 loads=0', report)
        self.assertIn('if input.r0 != 0\n  instructions=2 loads=1', report)
        report = self.report([(0, 0, 1, 0), skip, load])
        self.assertIn('if r0@pc1 == 0', report)
        self.assertNotIn('if input.', report)
        dag = [skip, load, (6, 1, 0, 2), (4, 0, 1, 0)]
        report = self.report(dag)
        self.assertIn('CFG bounds (per field)\n  instructions=2..4 loads=0..1 stores=0..1 branches=2 '
                      'flushes=0 read_bytes=0..8 write_bytes=0..8', report)
        self.assertIn('pc=2: 1 0 0 1 0 0 0 -> 4 if r1 == 0 else 3', report)
        rv = self.report(dag, options=('--kind', 'elf'))
        self.assertIn('native_instructions=3..9', rv)
        self.assertIn('fixed: 0 0 0 0 0 0 0 1 0 0 4', rv)
        self.assertIn('pc=3: 1 0 1 0 0 0 8 3 0 8 12 -> 4', rv)

    def test_loops(self):
        rows = [ONE, TEST, DEC, BACK]
        report = self.report(rows)
        self.assertIn('n = input.r0\n  instructions=2+3*n loads=0 stores=0 branches=1+2*n', report)
        rv = self.report(rows, options=('--kind', 'elf'))
        self.assertIn('native_instructions=3+6*n', rv)
        self.assertIn('executed_code_bytes=12+24*n', rv)
        stack = self.report(rows, options=('--object', 'loop', '--return', '0', '--homes', 'stack'))
        self.assertIn('native_instructions=37+8*n', stack)
        self.assertIn('spill_read_bytes=8+24*n spill_write_bytes=8+8*n', stack)
        # Don't infer a trip count if either the counter or step is wrong.
        for bad in [[(0, 0, 9, 0)] + rows, [ONE, TEST, (1, 0, 0, 1), BACK],
                    [(0, 1, 2, 0), TEST, DEC, BACK], [TEST, DEC, BACK],
                    [ONE, (6, 0, 0, 4), DEC, ONE, (7, 1, 3, 0)], [(6, 0, 0, 0)]]:
            report = self.report(bad)
            self.assertIn('k = returns via ', report)
            self.assertIn('termination not implied', report)
            self.assertNotIn('n = input', report)
        graph = self.report([TEST, (6, 1, 0, 2), BACK])
        self.assertIn('path-dependent; no finite bound inferred', graph)
        self.assertIn('pc=2: 1 0 0 1 0 0 0 -> 0', graph)
        self.assertNotIn('instructions=', graph)
        for rows in [[(7, 0, 0, 0)], [(6, 0, 0, 0), (7, 1, 1, 0)]]:
            report = self.report(rows)
            self.assertIn('no path to exit', report)
            self.assertNotIn('instructions=', report)

    def test_guard(self):
        # Named zero comparison, and a second entrance past the zero load.
        rows = [ONE, (0, 2, 0, 0), (2, 3, 0, 2), (2, 4, 2, 0), (1, 3, 3, 4),
                (6, 3, 0, 2), (7, 0, 2, 0), (7, 0, 3, 0), DEC, (7, 1, 8, 0)]
        self.assertIn('n = input.r0\n  instructions=7+8*n loads=0 stores=0 branches=2+3*n', self.report(rows))
        for at, row in [(1, (0, 2, 1, 0)), (3, (2, 4, 0, 2)), (9, (7, 1, 7, 0))]:
            mutant = rows.copy()
            mutant[at] = row
            self.assertIn('k = returns via nonzero', self.report(mutant))

    def test_system(self):
        src = self.work / 'Count.form'
        profile = self.work / 'Model.form'
        for f in (src, profile):
            shutil.copyfile(ROOT / 'examples/flow' / f.name, f)
        pin = '2:' + sha256(profile.read_bytes()).hexdigest() + ' Count'
        out = self.invoke('--cost', '--architecture', pin, src)
        self.assertEqual(out, self.invoke('--cost', src))
        self.assertIn('ordered effects for each prefix including raw bodies', out)
        self.assertIn('row 2 instructions=4 next=3 branch=5 ops=kcDI effects=riiq', out)
        self.assertNotIn('unpriced', out)
        self.assertIn('work count instructions=11+9*k local_frame_bytes=16 stack_bytes=32 repeat=2:next', out)
        self.assertIn('instructions=4 local_frame_bytes=16 proc count x', out)
        self.assertEqual([int(x) for x in re.findall(r'^instructions=(\d+)', out, re.M)], [4, 0, 4, 4, 1, 0, 3])
        self.invoke('--cost', '--architecture', '2:' + '0' * 64 + ' Count', src, reject='')
        src.write_text(src.read_text().replace('x = x + 1', 'x = x + 2'))
        self.invoke('--cost', src, reject='')

    def test_fail_closed(self):
        out = self.work / 'artifact'
        out.write_bytes(b'prior')
        good = LIB / 'ResultSum.form'
        for extra in [('--unverified',), ('--kind', 'serialized'), ('--reference', out),
                      ('--check',), ('--object', 'sum', '--kind', 'elf'), ('--assembly',)]:
            self.invoke('--cost', *extra, good, reject='')
        self.invoke('--cost', good, out, reject='')
        self.assertEqual(out.read_bytes(), b'prior')
        self.assertIn('exact\n  instructions=1 ', self.invoke('--cost', good))
        self.assertEqual(list(self.work.iterdir()), [out])
        copy_deps(self.work, 'ProgramResult')
        source = good.read_text()
        self.source.write_text(source.replace('x + y', 'x + x'))
        self.invoke('--cost', self.source, reject='declaration resultCorrect failed type checking')
        self.source.write_text(source.split('theorem resultCorrect')[0])
        self.invoke('--cost', self.source, reject='missing implementation proof')
        self.report([(7, 0, 2, 0)], reject='')  # target outside the image
        self.report([(10, 0, 0, 0)], reject='')
        self.invoke('--cost', '--kind', 'elf', LIB / 'ProgramBatch.form', reject='')


if __name__ == '__main__':
    compiler = Path(sys.argv.pop(1)).resolve() if len(sys.argv) > 1 else ROOT / 'form'
    unittest.main()
