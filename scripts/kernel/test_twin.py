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
            ('JoinEntry', 'if n > 95 goto fail', 'if n > 96 goto fail',
             'lt (lit 0x5f) n fail', 'lt (lit 0x60) n fail'),
            ('JoinEntry', 'lane = 0\nwaitAll:', 'lane = 1\nwaitAll:',
             'jwait state n z', 'jwait state n (lit 0x1)'),
            ('Join', 'call twinDoor 2', 'call twinDoor 1',
             'let two := lit 0x2;\n  let page := plus pages (mul lane (lit 0x2000));\n  let next',
             'let two := lit 0x1;\n  let page := plus pages (mul lane (lit 0x2000));\n  let next'),
            ('Join', 'x != 1 goto fail\nlane = lane + 1', 'x != 2 goto fail\nlane = lane + 1',
             'door two page (fun (ack : V) => eq ack one', 'door two page (fun (ack : V) => eq ack two'),
            # A successful first acknowledgement must not authorize early restore.
            ('Join', 'if lane != n goto waitAll', 'if lane != 1 goto waitAll',
             'eq next n (japply p n z)', 'eq next one (japply p n z)'),
            ('Join', 'lane = 0\napplyAll:', 'lane = 1\napplyAll:',
             'japply p n z', 'japply p n one'),
            ('Join', 'waitAll:\npage = addr twinPage\noff = lane * 8192',
             'waitAll:\npage = addr twinPage\noff = lane * 16384',
             'let page := plus pages (mul lane (lit 0x2000));\n  let next',
             'let page := plus pages (mul lane (lit 0x4000));\n  let next'),
            ('Apply', 'if action == 0', 'if action == 1', 'eq action z', 'eq action one'),
            ('Apply', 'if action > 2', 'if action > 3',
             'let two := lit 0x2;\n  let page := plus pages (mul lane (lit 0x2000));\n  let ptr',
             'let two := lit 0x3;\n  let page := plus pages (mul lane (lit 0x2000));\n  let ptr'),
            ('Apply', 'store64 t x 440', 'store64 t x 448', 'lit 0x1b8', 'lit 0x1c0'),
            ('Apply', 'store64 t 7', 'store64 t 2', 'store t z (lit 0x7)', 'store t z two'),
            ('Apply', 'if lane != n goto applyAll', 'if lane != 1 goto applyAll',
             'eq next n (store p z z done)', 'eq next one (store p z z done)'),
            ('Apply', 'store64 slot 0 16', 'store64 slot 0 8',
             'store ptr (lit 0x10) z', 'store ptr (lit 0x8) z'),
            ('Owner', 'if x != 0 goto fail\nx = call cpuCount', 'if x != 1 goto fail\nx = call cpuCount',
             'eq owner z', 'eq owner one'),
            ('Launch', 'if root == 0 goto skip', 'if root == 1 goto skip', 'eq root z skip', 'eq root one skip'),
            ('Launch', 'store64 page root 8', 'store64 page t 8', 'store page (lit 0x8) root', 'store page (lit 0x8) t'),
            ('Launch', 'call twinSnapshot page t', 'call twinSnapshot page self', 'snapshot page t', 'snapshot page self'),
            ('Launch', 'store64 slot t 16', 'store64 slot self 16',
             'store ptr (lit 0x10) t', 'store ptr (lit 0x10) self'),
            ('Owner', 'if x > 96 goto fail', 'if x > 97 goto fail',
             'lt (lit 0x60) n fail', 'lt (lit 0x61) n fail'),
            ('Owner', 'if x > 96 goto fail', 'if x > 16 goto fail',
             'lt (lit 0x60) n fail', 'lt (lit 0x10) n fail'),
            ('JoinEntry', 'if n > 95 goto fail', 'if n > 15 goto fail',
             'lt (lit 0x5f) n fail', 'lt (lit 0xf) n fail'),
            ('Owner', 'limit = x - 1', 'limit = x - 0', 'sat n one', 'sat n z'),
            ('Owner', 'high = load64 high 24', 'high = load64 high 16',
             'read64 taskMap (lit 0x18)', 'read64 taskMap (lit 0x10)'),
            ('Owner', 'if high > 255 goto fail', 'if high > 256 goto fail',
             'lt (lit 0xff) high fail', 'lt (lit 0x100) high fail'),
            ('Owner', 'left = high + 1', 'left = high + 0',
             'scan state self i (plus high one)', 'scan state self i (plus high z)'),
            # A mask is not wraparound for e.g. a three-slot prefix (high = 2).
            ('Launch', 'if i <= high goto indexed\ni = 0\nindexed:', 'i = i & high',
             'lt high inc (indexed z) (indexed inc)', 'indexed (band inc high)'),
            ('Launch', 'if i <= high goto indexed', 'if i < high goto indexed',
             'lt high inc (indexed z) (indexed inc)', 'lt inc high (indexed inc) (indexed z)'),
            ('Launch', 'i = 0\nindexed:', 'i = 1\nindexed:',
             'lt high inc (indexed z)', 'lt high inc (indexed one)'),
            ('Launch', 't = call taskAt i', 't = call taskAt high',
             'slot next (fun (t : V)', 'slot high (fun (t : V)'),
            ('Launch', 'if lane == limit goto done', 'if lane == 1 goto done',
             'eq more limit done', 'eq more one done'),
            ('Launch', 'store64 p lane', 'store64 p 0', 'store p z more', 'store p z z'),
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
                    self.assertEqual(twin.read_text().count('import TwinOwner\n'), 1)
                    twin.write_text(twin.read_text().replace('import TwinOwner\n', ''))
                    control, removed = re.subn(r'(?m)^law Twin(?:Owner|Launch)Checked .*\n', '', original)
                    self.assertEqual(removed, 2)
                    profile.write_text(control)
                    stale = check()
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_text(re.sub(r'(?m)^module Twin [0-9a-f]{64}$', 'module Twin ' + digest[1], control))
                    # Removing the two new laws changes the architecture contract.
                    # Check every retained Twin law and every generated flow, then
                    # require the original contract to reject the reduced profile.
                    control = subprocess.run([compiler, '--check', 'Twin.form'], cwd=root,
                                             capture_output=True, text=True, timeout=600)
                    self.assertEqual(control.returncode, 1, control.stderr)
                    self.assertRegex(control.stderr,
                                     r'\Aarchitecture contract differs; computed SHA256: [0-9a-f]{64}\n\Z')
                    lines = control.stdout.splitlines()
                    for retained in ('Admission', 'JoinEntry', 'Join', 'Apply'):
                        self.assertIn(f'checked ArchLaw_Twin{retained}Checked by term', lines)
                    for flow in ('Candidate', 'Snapshot', 'Start', 'Start_scan', 'Join',
                                 'Join_waitAll', 'Join_applyAll'):
                        self.assertIn(f'checked ArchFlow_twin{flow} by term', lines)
                    self.assertEqual(frame.read_bytes(), good)
