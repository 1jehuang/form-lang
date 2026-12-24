"""Repinning paired procedure/flow changes must not bypass Twin laws."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


class TwinLaws(unittest.TestCase):
    def test_repinned_changes(self):
        src = Path(__file__).resolve().parent
        compiler = src.parents[1] / 'form'
        cases = (
            ('Admission', 'if t == self', 'if t == 0', 'eq t self skip', 'eq t (lit 0x0) skip'),
            ('Admission', 'load64 t 200', 'load64 t 208', 'lit 0xc8', 'lit 0xd0'),
            ('Join', 'call twinDoor 2', 'call twinDoor 1', 'door two', 'door one'),
            ('Join', 'if x != 1 goto fail\npage', 'if x != 2 goto fail\npage',
             'let one := lit 0x1;\n  let done := ret z;\n  let fail := halt (lit 0x7d) (fun (ignored : V) => done);\n  let two',
             'let one := lit 0x2;\n  let done := ret z;\n  let fail := halt (lit 0x7d) (fun (ignored : V) => done);\n  let two'),
            ('Join', 'if action == 0', 'if action == 1', 'eq action z', 'eq action one'),
            ('Join', 'store64 t x 440', 'store64 t x 448', 'lit 0x1b8', 'lit 0x1c0'),
            ('Join', 'store64 t 7', 'store64 t 2', 'store t z (lit 0x7)', 'store t z two'),
            ('Owner', 'if x != 0 goto fail\nx = call cpuCount', 'if x != 1 goto fail\nx = call cpuCount',
             'eq owner z', 'eq owner one'),
            ('Launch', 'if root == 0 goto skip', 'if root == 1 goto skip', 'eq root z skip', 'eq root one skip'),
            ('Launch', 'store64 page root 8', 'store64 page t 8', 'store page (lit 0x8) root', 'store page (lit 0x8) t'),
            ('Launch', 'call twinSnapshot page t', 'call twinSnapshot page self', 'snapshot page t', 'snapshot page self'),
            ('Launch', 'store64 p t', 'store64 p self', 'store p z t', 'store p z self'),
            ('Launch', 'call twinDoor 1', 'call twinDoor 2', 'door one', 'door (lit 0x2)'),
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for source in src.glob('*.form'):
                shutil.copyfile(source, root / source.name)
            frame = root / 'frame'

            def check():
                return subprocess.run([compiler, '--proof-frame', 'Twin.form', frame],
                                      cwd=root, capture_output=True, text=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            profile = root / 'Architecture.form'
            original = profile.read_text()
            for law, proc, bad_proc, plan, bad_plan in cases:
                with self.subTest(change=bad_proc):
                    profile.write_text(original)
                    for name, old, new in (('Twin.form', proc, bad_proc),
                                           ('TwinFlow.form', plan, bad_plan)):
                        text = (src / name).read_text()
                        self.assertEqual(text.count(old), 1)
                        (root / name).write_text(text.replace(old, new))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(r'(?m)^module Twin [0-9a-f]{64}$',
                                             'module Twin ' + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr,
                                     f'declaration Twin{law}Checked failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)

                    if law not in ("Owner", "Launch"):
                        continue
                    # Control: the same modified pair must still satisfy flow correspondence
                    # and the original laws with only the new coverage removed.
                    twin = root / 'Twin.form'
                    twin.write_text(twin.read_text().replace('import TwinOwner\n', ''))
                    control = re.sub(r'(?m)^law Twin(?:Owner|Launch)Checked .*\n', '', original)
                    profile.write_text(control)
                    stale = check()
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_text(re.sub(r'(?m)^module Twin [0-9a-f]{64}$', 'module Twin ' + digest[1], control))
                    accepted = check()
                    self.assertEqual(accepted.returncode, 0, accepted.stderr)
                    frame.write_bytes(good)
