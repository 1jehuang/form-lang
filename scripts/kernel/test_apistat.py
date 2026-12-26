"""Exact private mount-root classification survives neither stale nor paired drift."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class ApiStat(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Stat.form'
        code = source.read_bytes()

        def check():
            return self.run_tool(FORM, '--proof-frame', 'Stat.form', frame, check=False)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        flow = self.cwd / 'StatFlow.form'
        marker = b'def StatMount : Prop :='
        plan, law = flow.read_bytes().split(marker)
        cases = [
            (b'if p == 0 goto other', b'if p == 0 goto root',
             b'eq path (lit StatZero) miss', b'eq path (lit StatZero) hit'),
            (b'n = call nsLen p', b'n = call nsLen node',
             b'nsLen path (fun', b'nsLen node (fun'),
            (b'call apiZone p n 1', b'call apiZone p n 0',
             b'apiZone path n (lit StatWordOne)', b'apiZone path n (lit StatZero)'),
            (b'call apiZone p n 1', b'call apiZone p p 1',
             b'apiZone path n (lit StatWordOne)', b'apiZone path path (lit StatWordOne)'),
            (b'if n == 0 goto other', b'if n != 0 goto other',
             b'eq i (lit StatZero) miss hit', b'eq i (lit StatZero) hit miss'),
        ]
        failed = b'StatRootChecked'
        for before, after, old, new in cases:
            with self.subTest(mutation=after):
                self.assertEqual(plan.count(old), 1)
                flow.write_bytes(plan.replace(old, new) + marker + law)
                self.assertEqual(code.count(before), 1)
                source.write_bytes(code.replace(before, after))
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 b'declaration ' + failed + b' failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
