"""Repin coherent socketpair loan faults against unchanged trace laws."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class PairLoan(unittest.TestCase):
    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'PairLoan', 'PairLoanFlow', 'PairLoanLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            frame = root / 'frame'
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()

            def check():
                return subprocess.run([FORM, '--proof-frame', 'PairLoan.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for name, old, new, term, replacement in (
                ('Allow', 'own - 2048', 'own - 1024', '0x800', '0x400'),
                ('Allow', 'own == box', 'own == d', 'eq own box', 'eq own d'),
                ('Allow', 'load64 own 0', 'load64 own 8', 'own (lit 0x0)', 'own (lit 0x8)'),
                ('Allow', 'own == 0', 'own == 1', 'count (lit 0x0)', 'count (lit 0x1)'),
                ('Allow', '0 -% 95', '0 -% 94', '0x5f', '0x5e'),
                ('Allow', 'return d', 'return box', 'ret d', 'ret box'),
                ('Take', 'n != 9', 'n != 8', '0x9', '0x8'),
                ('Take', 'n + 1', 'n + 2', '0x1)', '0x2)'),
                ('Drop', 'n != 9', 'n != 8', '0x9', '0x8'),
                ('Drop', 'n - 1', 'n - 2', '0x1)', '0x2)'),
                ('Drop', 'refs != 0', 'refs != 1', 'eq refs z', 'eq refs (lit 0x1)'),
                ('Drop', 'localShutdown p 3', 'localShutdown p 1', '0x3)', '0x1)'),
                ('Drop', 'p 0 48', 'p 0 40', '0x30', '0x28'),
                ('Drop', 'p 0 16', 'p 0 8', '0x10', '0x8'),
                *((op, 'store64 ring n 131080', 'store64 ring n 131072',
                   'store ring slot', 'store ring (lit 0x20000)') for op in ('Take', 'Drop')),
                *((op, 'load64 ring 131080', 'load64 ring 131072',
                   'read64 ring slot', 'read64 ring (lit 0x20000)') for op in ('Take', 'Drop')),
            ):
                decl = 'Loan' + name + 'Checked'
                with self.subTest(decl=decl, mutation=new):
                    for file, marker, before, after in (
                        ('PairLoan.form', 'proc loan', old, new),
                        ('PairLoanFlow.form', 'def Loan', term, replacement),
                    ):
                        prefix, start, rest = (HERE / file).read_text().partition(marker + name)
                        body, sep, tail = rest.partition(marker)
                        self.assertEqual(body.count(before), 1)
                        (root / file).write_text(prefix + start + body.replace(before, after) + sep + tail)
                    profile.write_bytes(pinned)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module PairLoan [0-9a-f]{64}$',
                                             b'module PairLoan ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
