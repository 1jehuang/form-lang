"""Repin matching controller/worker code and plans, including old rejection witnesses."""
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from host_fixture import architecture, stage_host

ROOT = Path(__file__).resolve().parent
FORM = ROOT.parents[1] / 'form'


class PeerReceipt(unittest.TestCase):
    def test_paired_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            cwd = Path(tmp)
            profile = stage_host(cwd)

            def check(output='frame'):
                return subprocess.run([FORM, '--proof-frame', '--architecture', architecture(profile),
                                       'PeerWorker.form', output],
                                      cwd=cwd, timeout=90, capture_output=True)

            check().check_returncode()
            frame = cwd / 'frame'
            original = frame.read_bytes()
            baseline = profile.read_text()
            receipt = cwd / 'PeerReceipt.form'
            source = (cwd / 'PeerWorker.form').read_text()
            flow = (cwd / 'PeerWorkerFlow.form').read_text()
            checked = receipt.read_text()
            for proc, law, code, replacement, plan, alternate in (
                ('peerStart', 'Reserve', 'store64 p 2', 'store64 p 1',
                 'store p z (lit 0x2)', 'store p z one'),
                ('peerStart', 'Reserve', 'if r != 8', 'if r != 4',
                 'eq n (lit 0x8)', 'eq n (lit 0x4)'),
                ('peerLoop', 'Publish', 'if r != 1', 'if r != 2',
                 'eq token one', 'eq token (lit 0x2)'),
                ('peerLoop', 'Publish', 'store64 p r 64', 'store64 p 1 64',
                 'store p (lit 0x40) result', 'store p (lit 0x40) one'),
                ('peerLoop', 'Publish', 'fd token 8 0 1', 'fd token 8 0 0',
                 '0x8) z one', '0x8) z z'),
                ('peerJoin', 'Rearm', 'if r != 8', 'if r != 4',
                 'eq n (lit 0x8)', 'eq n (lit 0x4)'),
                ('peerJoin', 'Rearm', '56\nif r != 1', '56\nif r != 2',
                 'eq token one', 'eq token (lit 0x2)'),
                ('peerJoin', 'Rearm', '64\nif r != 1', '64\nif r != 0',
                 'eq result one', 'eq result z'),
            ):
                with self.subTest(proc=proc, change=code):
                    receipt.write_text(checked)
                    profile.write_text(baseline)
                    prefix, body = source.split('proc ' + proc)
                    self.assertIn(code, body.split('\nend')[0])
                    (cwd / 'PeerWorker.form').write_text(prefix + 'proc ' + proc + body.replace(code, replacement, 1))
                    parts = re.split(r'(?=^(?:def|theorem) )', flow, flags=re.M)
                    for i, part in enumerate(parts):
                        if 'Plan_' + proc + ' ' in part or part.startswith('def Plan_' + proc + '_park '):
                            parts[i] = part.replace(plan, alternate)
                    self.assertNotEqual(flow, ''.join(parts))
                    (cwd / 'PeerWorkerFlow.form').write_text(''.join(parts))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    pin = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(pin, stale.stderr)
                    self.assertEqual(frame.read_bytes(), original)
                    profile.write_text(re.sub(r'module PeerWorker [0-9a-f]{64}',
                                              'module PeerWorker ' + pin[1].decode(), baseline))
                    bad = check()
                    self.assertEqual(bad.returncode, 1)
                    self.assertEqual(bad.stderr, f'declaration Peer{law}Checked failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), original)

                    # Without the receipt obligations the synchronized change
                    # must pass all legacy laws and the actual ArchFlow checks.
                    receipt.write_text('import PeerWorkerFlow\n')
                    legacy = re.sub(r'^law Peer(?:Reserve|Publish|Rearm)Checked .*\n', '', baseline, flags=re.M)
                    profile.write_text(legacy)
                    stale = check('control')
                    pin = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(pin, stale.stderr)
                    profile.write_text(re.sub(r'module PeerWorker [0-9a-f]{64}',
                                              'module PeerWorker ' + pin[1].decode(), legacy))
                    control = check('control')
                    self.assertEqual(control.returncode, 0, control.stderr)


if __name__ == '__main__':
    unittest.main()
