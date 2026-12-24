"""Reference proof regressions. No guest execution or image build."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from mutation_plan import plan_name


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class SharedProof(unittest.TestCase):
    def test_repinned_references(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            pending = ['Architecture', 'Shared']
            while pending:
                dst = root / (pending.pop() + '.form')
                if not dst.exists():
                    shutil.copyfile(HERE / dst.name, dst)
                    pending.extend(re.findall(r'^import (\w+)', dst.read_text(), re.M))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Shared.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for proc, declaration, before, after, old, new in (
                ('shareRef', 'RefCounts', 'may >> 55', 'may >> 54', 'lit 0x37', 'lit 0x36'),
                ('shareRef', 'RefCounts', 'if add == 0', 'if add == 1',
                 'eq add (lit 0x0)', 'eq add (lit 0x1)'),
                ('shareRef', 'RefCounts', 'if total == 0', 'if total == 1',
                 'eq total13 (lit 0x0)', 'eq total13 (lit 0x1)'),
                ('shareRef', 'RefCounts', 'writers < may', 'writers < total',
                 'lt writers14 (shr (band bits (lit 0x80000000000000)) (lit 0x37))',
                 'lt writers14 total13'),
                ('shareRef', 'RefCounts', 'writers + may', 'writers + add',
                 'plus writers14 (shr (band bits (lit 0x80000000000000)) (lit 0x37))',
                 'plus writers14 add'),
                ('shareRef_save', 'RefRelease', 'total != 0', 'writers != 0',
                 'eq total (lit 0x0)', 'eq writers (lit 0x0)'),
                ('shIdle', 'RefRecycle', 'kind != 2', 'kind != 1',
                 'eq kind0 (lit 0x2)', 'eq kind0 (lit 0x1)'),
            ):
                with self.subTest(change=after):
                    profile.write_bytes(pinned)
                    plan = plan_name(pinned.decode(), proc)
                    for file, prefix, end, a, b in (
                        ('Shared.form', 'proc ' + proc.split('_')[0], '\nend', before, after),
                        ('SharedFlow.form', 'def ' + plan, '\ndef ', old, new),
                    ):
                        text = (HERE / file).read_text()
                        start = text.index(prefix + ' ')
                        stop = text.index(end, start)
                        self.assertIn(a, text[start:stop])
                        (root / file).write_text(text[:start] + text[start:stop].replace(a, b) + text[stop:])
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Shared [0-9a-f]{64}$',
                                             b'module Shared ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
