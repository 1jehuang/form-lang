"""Check spine laws before and after isolated, same-sort operand faults."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

MACHINE = Path(__file__).resolve().parent / 'machine'
FORM = MACHINE.parents[2] / 'form'
CASES = [
    ('Cells', 'spRecord', 'old ret older) :=', 'ret old older) :='),
    ('Writes', 'spWrites', 'loc u m result :=', 'loc u result m :='),
    ('Install', 'spInstall', 'old dest older)', 'dest old older)'),
    ('Handoff', 'spHandoff', 'keep arg (kLit W M e start)', 'keep arg (kLit W M e site)'),
    ('Moves', 'spCall', '(kLit W M e n)) bp', '(kLit W M e a)) bp'),
    ('Bound', 'spBound', 'use xNone m bp pc', 'use xNone m pc bp'),
    ('Tuple', 'spTuple', 'ZTuple W M m bp sp pc s :=', 'ZTuple W M m sp bp pc s :='),
    ('Unwind', 'spNumber', 'path : ZPath W M e p u r) : ZNum u :=',
     'path : ZPath W M e p u r) : ZNum r :='),
    ('Admit', 'spAdmit', 'let addr := loc (xMore u);', 'let addr := loc u;'),
    ('Operate', 'spOperate', 'let floor := zBottom p u;', 'let floor := zBottom p r;'),
    ('Step', 'spStep', 'grant old ret older h', 'grant ret old older h'),
    ('Prefix', 'spPrefixes', 'step v l s hist pc', 'step v l s (xDone W) pc'),
    ('Run', 'spRun', 'let single := xVisit W pc b n', 'let single := xVisit W n b pc'),
    ('Price', 'spPaid', 'spHandoff site code start p', 'spHandoff code site start p'),
    ('Certified', 'spConnected', 'use mid prefix u boot', 'use mid h u boot'),
    ('Certified', 'spPrice', 'spConnected site code start p', 'spConnected site code code p'),
]


class Spine(unittest.TestCase):
    def test_spine(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for source in MACHINE.glob('*.form'):
                (root / source.name).write_bytes(source.read_bytes())

            def check(path, theorem, phase):
                start = time.monotonic()
                result = subprocess.run([FORM, '--check', path], cwd=root,
                                        capture_output=True, text=True)
                print(f'{phase} {theorem} {time.monotonic() - start:.3f}s', flush=True)
                if phase == 'reject':
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertRegex(result.stderr, rf'{path.stem}\.form:\d+: declaration {theorem} failed type checking\n?$')
                else:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn(f'checked {theorem} by term', result.stdout + result.stderr)

            for module, theorem, before, after in CASES:
                with self.subTest(theorem=theorem):
                    path = root / f'Spine{module}.form'
                    original = path.read_text()
                    check(path, theorem, 'accept')
                    self.assertEqual(original.count(before), 1)
                    try:
                        path.write_text(original.replace(before, after))
                        check(path, theorem, 'reject')
                    finally:
                        path.write_text(original)
                        check(path, theorem, 'restore')


if __name__ == '__main__':
    if len(sys.argv) == 2 and not sys.argv[1].startswith('-'):
        FORM = Path(sys.argv.pop()).resolve()
    unittest.main()
