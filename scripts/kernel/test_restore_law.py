"""Coordinated decoder and plan changes after source closure repinning."""
import os
from pathlib import Path
import tempfile
import unittest

import test_machine


class RestoreProofs(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_decoder_survives_replanning(self):
        cases = [
            ('Entry', 'total < 64', 'total < 63', 'lt total (lit 0x40)', 'lt total (lit 0x3f)'),
            ('End', 'x = load64 h 48', 'x = load64 h 40',
             'read64 h (lit 0x30)', 'read64 h (lit 0x28)'),
            ('Row', 'left < 56', 'left < 55',
             'lt (sat total off) (lit 0x38)', 'lt (sat total off) (lit 0x37)'),
            ('Row', 'n >= 4096', 'n >= 4097', 'lt n14 (lit 0x1000)', 'lt n14 (lit 0x1001)'),
            ('Row', 'if size > left', 'if size < left',
             'lt (sat total (plus (plus off (lit 0x38)) n14)) size31',
             'lt size31 (sat total (plus (plus off (lit 0x38)) n14))'),
            ('Row', 'call volumeTree first\nreturn ok', 'call volumeTree first\nreturn 1',
             'ret ok41', 'ret (lit 0x1)'),
        ]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self.cwd = Path(tmp)
            self.healthy_outputs = {}
            for law, source, replacement, plan, changed in cases:
                with self.subTest(source=source):
                    baseline = self._valid_frame('VolumeRead')
                    for module, old, new in [('VolumeRead', source, replacement),
                                             ('VolumeReadFlow', plan, changed)]:
                        path = self.cwd / (module + '.form')
                        raw = path.read_bytes()
                        self.assertEqual(raw.count(old.encode()), 1)
                        path.write_bytes(raw.replace(old.encode(), new.encode()))
                    self._assert_repinned_rejected(baseline, f'Restore{law}Checked'.encode())
