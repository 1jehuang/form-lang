"""Host-only virtual terminal proof frames. Never execute the guest."""
import unittest

import test_machine


class VirtualTerminalFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_settings(self):
        self.healthy_outputs = {}
        # Change both sides of flow equality. The independent laws must still fail.
        for law, old, new, plan, spec, mutant in (
            (b'VtDeniedChecked', b'if r == 0 goto fault\np = s + 64',
             b'if r == 0 goto advance\np = s + 64', 'VtAccessPlan.form',
             b'eq ok zero fault (copy', b'eq ok zero advance (copy'),
            # VtSlotChecked uses vtSmall, checked first in the imported plan.
            (b'vtSmall', b'127 & i', b'255 & i', 'VtLinePlan.form',
             b'band (lit 0x7f) seq', b'band (lit 0xff) seq'),
        ):
            with self.subTest(law=law):
                baseline = self._valid_frame('TtySettings')
                for name, before, after in (('TtySettings.form', old, new), (plan, spec, mutant)):
                    path = self.cwd / name
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(before), 1, name)
                    if name == 'TtySettings.form' and law == b'VtDeniedChecked':
                        self.assertEqual(raw.count(b'seen = seen + n'), 1)
                        raw = raw.replace(b'seen = seen + n', b'advance:\nseen = seen + n')
                    path.write_bytes(raw.replace(before, after))
                self._assert_repinned_rejected(baseline, law)

        self._check_flows('TtySettings', (
            (b'vtStart', b'store64 s v', b'store64 s 0'),
            (b'vtEat', b'n > 255', b'n > 256'),
            (b'vtEat', b'n == 255', b'n == 256'),
            (b'vtEat', b'c == 10 goto append', b'c == 11 goto append'),
            (b'vtEat', b'c == 4 goto commit', b'c == 4 goto append'),
            (b'vtEat', b'store64 s 1 48', b'store64 s 0 48'),
            (b'vtPump', b'i > tail', b'i >= tail'),
            (b'vtPump', b'c > 128', b'c > 129'),
            (b'vtPump', b'store64 s tail', b'store64 s i'),
            (b'vtPump', b'store64 s 0 8', b'store64 s 1 8'),
            (b'vtPump_scan', b'127 & i', b'255 & i'),
            (b'vtPump_scan', b'i < tail', b'i <= tail'),
            (b'vtIO', b'used > 256', b'used > 257'),
            (b'vtIO', b'n == 0 goto consume', b'n == 0 goto empty'),
            (b'vtIO', b'n = count', b'n = used'),
            (b'vtIO', b'userOk buf n 1', b'userOk buf n 0'),
            (b'vtIO', b'if r == 0 goto fault\np = s', b'if r == 0 goto consume\np = s'),
            (b'vtIO', b'count = 4096', b'count = 4097'),
        ))

    def test_modifiers(self):
        self._check_flows('TtyRead', (
            (b'vtLetter', b'm & 12', b'm & 4'),
            (b'vtLetter', b'm & 3', b'm & 1'),
            (b'vtLetter', b'm = m & bit', b'm = m | bit'),
            (b'vtLetter', b'down != 1', b'down == 0'),
            (b'vtLetter', b'code == 32 goto eof', b'code == 33 goto eof'),
        ))

    def test_cells(self):
        self._check_flows('TtyWrite', (
            (b'vtChar', b'i >= 2000', b'i > 2000'),
            (b'vtChar_scroll', b'i < 1920', b'i <= 1920'),
        ))

    def test_paint(self):
        self._check_flows('TtyJob', (
            (b'vtPaint', b'ptr != t', b'ptr == t'),
            (b'vtPaint', b'pitch < 2560', b'pitch < 2556'),
            (b'vtPaint', b'pitch > 16384', b'pitch > 16388'),
            (b'vtPaint', b'pitch * 480', b'pitch * 479'),
            (b'vtPaint', b'stop > 2000', b'stop > 2001'),
            (b'vtPaint_line', b'y < 16', b'y <= 16'),
        ))

    def test_query(self):
        self.healthy_outputs = {}
        # Matching short preflights leave flow equality intact.
        baseline = self._valid_frame('TtyControl')
        for name, old, new in (
            ('TtyControl.form', b'userOk dst 44 1', b'userOk dst 43 1'),
            ('VtQueryPlan.form', b'valid dst (lit 0x2c) (lit 0x1) (fun',
             b'valid dst (lit 0x2b) (lit 0x1) (fun'),
        ):
            path = self.cwd / name
            raw = path.read_bytes()
            self.assertEqual(raw.count(old), 1, name)
            path.write_bytes(raw.replace(old, new))
        self._assert_repinned_rejected(baseline, b'vtWideChecked')

        self._check_flows('TtyControl', (
            (b'vtInfo', b'0x802c542a goto extended', b'0x802c542b goto extended'),
            (b'vtInfo', b'userOk dst 44 1', b'userOk dst 43 1'),
            (b'vtInfo', b'userOk dst 44 1', b'userOk dst 44 0'),
            (b'vtInfo', b'44 1\nif v == 0 goto fault', b'44 1\nif v == 0 goto common'),
            (b'vtInfo', b'store32 dst 38400 36', b'store32 dst 38401 36'),
            (b'vtInfo', b'store32 dst 38400 40', b'store32 dst 38401 40'),
            (b'vtInfo', b'store32 dst 38400 36', b'store32 dst 38400 40'),
            (b'vtInfo', b'store32 dst 38400 40', b'store32 dst 38400 36'),
            (b'vtInfo', b'userOk dst 36 1', b'userOk dst 35 1'),
            (b'vtInfo', b'256 < used', b'257 < used'),
            (b'vtInfo', b'used - consumed', b'used + consumed'),
        ))


if __name__ == '__main__':
    unittest.main()
