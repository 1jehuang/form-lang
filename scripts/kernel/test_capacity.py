"""Repin first the procedure, then its matching plan, never the policy."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class CapacityTests(unittest.TestCase):
    def check_mutation(self, cut, old, new, plan, replacement):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for source in HERE.glob('*.form'):
                shutil.copyfile(source, root / source.name)
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Platform.form', frame],
                                      cwd=root, capture_output=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            profile = root / 'Architecture.form'
            for name, before, after, declaration in (
                    ('Platform', old, new, 'ArchFlow_platformCall_' + cut),
                    ('PlatformFlow', plan, replacement, 'CapacityChecked')):
                source = root / (name + '.form')
                text = source.read_text()
                self.assertEqual(text.count(before), 1)
                source.write_text(text.replace(before, after))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Platform [0-9a-f]{64}$',
                                         b'module Platform ' + digest[1], profile.read_bytes())
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr.decode(),
                                 f'declaration {declaration} failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)

    def test_single_mask(self):
        self.check_mutation('reportMask', 'store64 c 1\nreturn 8', 'store64 c 2\nreturn 8',
                            '(emit (lit 0x1))', '(emit (lit 0x2))')

    def test_dual_mask(self):
        self.check_mutation('reportMask', 'store64 c 3\nreturn 8', 'store64 c 1\nreturn 8',
                            '(emit (lit 0x3))', '(emit (lit 0x1))')

    def test_wrong_count(self):
        self.check_mutation('reportMask', 'if value == 2 goto dual', 'if value == 1 goto dual',
                            'eq n (lit 0x2)', 'eq n (lit 0x1)')

    def test_wrong_resource(self):
        self.check_mutation('limit', 'if id == 6 goto tasks', 'if id == 5 goto tasks',
                            'eq resource (lit 0x6)', 'eq resource (lit 0x5)')

    def test_fixed_task_cap(self):
        self.check_mutation('limit', 'value = call taskBound', 'value = call taskBound\nvalue = 64',
                            '(bound emit)', '(bound (fun (ignored : V) => emit (lit 0x40)))')

    def test_wrong_hard_cap(self):
        self.check_mutation('limit', 'store64 d value 8', 'store64 d 64 8',
                            'both dst n n done', 'both dst n (lit 0x40) done')


if __name__ == '__main__':
    unittest.main()
