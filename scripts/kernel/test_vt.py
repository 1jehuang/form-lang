"""Host-only virtual terminal proof frames. Never execute the guest."""
import unittest

import test_machine


class VirtualTerminalFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    @classmethod
    def setUpClass(cls):
        # A healthy proof checks all 128 peers. Reuse only the exact root,
        # checker, mode and source bytes; every mutant still runs twice.
        cls.healthy_outputs = {}
        cls.addClassCleanup(cls.healthy_outputs.clear)

    def test_paired_guards(self):
        # Mutate the implementation and its flow plan, never the independent law.
        for module, plan, law, old, new, spec, mutant in (
            ('TtyRead', 'VtLetterPlan', b'VtOrdinalChecked',
             b'x = 31 & x', b'x = 15 & x',
             b'band (lit 0x1f) ch', b'band (lit 0xf) ch'),
            ('TtyWrite', 'VtCellPlan', b'VtLfChecked',
             b'x & 21474836480', b'x & 4294967296',
             b'band bits (lit 0x500000000)) (lit 0x0) mapped',
             b'band bits (lit 0x100000000)) (lit 0x0) mapped'),
            ('TtyRead', 'VtNavPlan', b'NavRoomChecked',
             b'n >= 254 goto retry', b'n >= 255 goto retry',
             b'arrow := lt n (lit 0xfe)', b'arrow := lt n (lit 0xff)'),
            ('TtyWrite', 'VtCursorPlan', b'VtClampChecked',
             b'n >= 2000 goto done', b'n >= 2001 goto done',
             b'lt n (lit vc2000) (write64', b'lt n (lit 0x7d1) (write64'),
            ('TtyWrite', 'VtCursorPlan', b'VtWipeChecked',
             b'hi > 2000 goto done', b'hi > 2001 goto done',
             b'lt lo hi (lt limit hi done clear)', b'lt lo hi (lt (lit 0x7d1) hi done clear)'),
            ('TtyJob', 'VtOutputPlan', b'VtDigitChecked',
             b'a > 999 goto reject', b'a > 1000 goto reject',
             b'lt (lit 0x3e7) a (write64 s z', b'lt (lit 0x3e8) a (write64 s z'),
            ('TtyControl', 'VtQueryPlan', b'vtIoChecked',
             b's = v & 0x500000100', b's = v & 0x700000100',
             b'vtIoMask : W64 := 0x500000100', b'vtIoMask : W64 := 0x700000100'),
            ('TtyControl', 'VtQueryPlan', b'vtInputChecked',
             b'input & 0x500000100', b'input & 0x500000101',
             b'vtIoMask)) diff accept reject', b'0x500000101)) diff accept reject'),
        ):
            with self.subTest(law=law):
                baseline = self._valid_frame(module)
                for name, before, after in ((module, old, new), (plan, spec, mutant)):
                    path = self.cwd / (name + '.form')
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(before), 1, name)
                    path.write_bytes(raw.replace(before, after))
                self._assert_repinned_rejected(baseline, law)

    def test_settings(self):
        # Change both sides of flow equality. The independent laws must still fail.
        for law, old, new, plan, spec, mutant in (
            (b'vtKeepLFChecked', b'p = p & 12\nif p != 0 goto offer',
             b'p = p & 4\nif p != 0 goto offer', 'VtLinePlan.form',
             b'eq (band held (lit 0xc)) (lit vtZero) enter (offer ch)',
             b'eq (band held (lit 0x4)) (lit vtZero) enter (offer ch)'),
            (b'VtDeniedChecked', b'if r == 0 goto fault\np = s + 64',
             b'if r == 0 goto advance\np = s + 64', 'VtAccessPlan.form',
             b'eq ok zero fault (copy', b'eq ok zero advance (copy'),
            (b'VtModeChecked', b'mode & 8', b'mode & 4', 'VtLinePlan.form',
             b'band m (lit 0x8)', b'band m (lit 0x4)'),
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
            (b'vtPump_scan', b'p == 2 goto retry', b'p == 3 goto retry'),
            (b'vtPump_scan', b'p != 0 goto flush', b'p == 0 goto flush'),
            (b'vtPump_scan', b'p = i - 1', b'p = i - 0'),
            (b'vtPump_scan', b'store64 s p', b'store64 s i'),
            (b'vtPump_scan', b'p = load64 s 8', b'p = load64 s 16'),
            (b'vtPump_scan', b'p & 12', b'p & 4'),
            (b'vtPump_scan', b'p != 0 goto offer', b'p == 0 goto offer'),
            (b'vtPump_scan', b'c != 10 goto offer', b'c != 13 goto offer'),
            (b'vtPump_scan', b'p & 256', b'p & 128'),
            (b'vtPump_scan', b'p == 0 goto offer', b'p != 0 goto offer'),
            (b'vtPump_scan', b'c = 13', b'c = 10'),
            (b'vtStart', b'store64 s 0 56', b'store64 s 2 56'),
            (b'vtEat', b'mode = load64 s 56', b'mode = load64 s 48'),
            (b'vtEat', b'mode & 2', b'mode & 8'),
            (b'vtEat', b'mode & 8', b'mode & 2'),
            (b'vtEat', b'raw != 0 goto immediate', b'raw == 0 goto immediate'),
            (b'vtEat', b'store64 s 1 24\nappend', b'store64 s 0 24\nappend'),
            (b'vtEat', b'clear:\nif quiet != 0', b'clear:\nif quiet == 0'),
            (b'vtEat_discard', b'quiet != 0 goto idle\ncall vtChar', b'quiet == 0 goto idle\ncall vtChar'),
            (b'vtEat_append', b'quiet != 0 goto boundary', b'quiet == 0 goto boundary'),
            (b'vtEat_append', b'raw != 0 goto idle', b'raw == 0 goto idle'),
            (b'vtEat_append', b'store8 p c 64', b'store8 p c 63'),
            (b'vtEat_append', b'call vtChar 32', b'call vtChar 9'),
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
            (b'vtNavKey', b'103 goto up', b'113 goto up'),
            (b'vtNavKey', b'return 54', b'return 53'),
            (b'vtNav', b'down >= 3', b'down >= 2'),
            (b'vtNav', b'n & 15', b'n & 7'),
            (b'vtNav', b'n & 10', b'n & 8'),
            (b'vtNav', b'load64 s 48', b'load64 s 40'),
            (b'vtNav_append', b'n >= 254', b'n >= 255'),
            (b'vtNav_append', b'n >= 253', b'n >= 254'),
            (b'vtNav_append', b'n >= 256', b'n >= 257'),
            (b'vtNav_append', b'store8 p 126 67', b'store8 p 126 66'),
            (b'vtNav_append', b'store64 s n 16', b'store64 s n 8'),
            (b'vtNav_append', b'return 2', b'return 1'),
            (b'vtLetter', b'x = m & 12', b'x = m & 4'),
            (b'vtLetter', b'bit = m & 12', b'bit = m & 8'),
            (b'vtLetter', b'bit != 0 goto chord', b'bit == 0 goto chord'),
            (b'vtLetter', b'x < 97 goto skip', b'x < 96 goto skip'),
            (b'vtLetter', b'x > 122 goto skip', b'x > 123 goto skip'),
            (b'vtLetter', b'x = 31 & x', b'x = 15 & x'),
            (b'vtLetter', b'load64 session 56', b'load64 session 48'),
            (b'vtLetter', b'x & 10', b'x & 8'),
            (b'vtLetter', b'x != 10 goto strict', b'x == 10 goto strict'),
            (b'vtLetter', b'm = 4\ngoto lookup', b'm = 5\ngoto lookup'),
            (b'vtLetter', b'm & 3', b'm & 1'),
            (b'vtLetter', b'm = m & bit', b'm = m | bit'),
            (b'vtLetter', b'down != 1', b'down == 0'),
            (b'vtLetter', b'code == 32 goto eof', b'code == 33 goto eof'),
        ))

    def test_cells(self):
        self._check_flows('TtyWrite', (
            (b'vtAction', b'i >= 2000', b'i > 2000'),
            (b'vtAction', b'hi = lo + 80', b'hi = lo + 81'),
            (b'vtAction', b'a > 2 goto done', b'a > 3 goto done'),
            (b'vtAction', b'hi = i + 1', b'hi = i + 2'),
            (b'vtAction_stride', b'y = y - n', b'y = y + n'),
            (b'vtAction_stride', b'x = x + n', b'x = x - n'),
            (b'vtAction_stride', b'x = b - 1', b'x = b - 0'),
            (b'vtAction_clamp', b'x < 80', b'x < 81'),
            (b'vtAction_clamp', b'y < 25', b'y < 26'),
            (b'vtAction_clamp', b'n >= 2000', b'n > 2000'),
            (b'vtAction_wipe', b'lo >= hi', b'lo > hi'),
            (b'vtAction_wipe', b'hi > 2000', b'hi > 2001'),
            (b'vtAction_wipe', b'kFill p 32 n', b'kFill p 33 n'),
            (b'vtChar', b'i >= 2000', b'i > 2000'),
            (b'vtChar', b'x & 21474836480', b'x & 4294967296'),
            (b'vtChar', b'x != 0 goto downRow', b'x == 0 goto downRow'),
            (b'vtChar', b'n = i + 80', b'n = i + 79'),
            (b'vtChar_blank', b'n = n - 80', b'n = n - 79'),
            (b'vtChar_scroll', b'i < 1920', b'i <= 1920'),
        ))

    def test_paint(self):
        self._check_flows('TtyJob', (
            (b'vtOut', b's + 320', b's + 312'),
            (b'vtOut', b'c == 59 goto split', b'c == 58 goto split'),
            (b'vtOut', b'mode != 2 goto reject', b'mode != 3 goto reject'),
            (b'vtOut', b'store64 s 4', b'store64 s 3'),
            (b'vtOut_digit', b'a > 999', b'a > 1000'),
            (b'vtOut_digit', b'a * 10', b'a * 11'),
            (b'vtOut', b'c >= 64 goto final', b'c >= 65 goto final'),
            (b'vtOut', b'final:\nstore64 s 0', b'final:\nstore64 s 1'),
            (b'vtOut', b'c > 126 goto done', b'c > 125 goto done'),
            (b'vtOut', b'vtAction g c a b', b'vtAction g c b a'),
            (b'vtOut', b'reset:\nstore64 s 0', b'reset:\nstore64 s 1'),
            (b'vtOut', b'vtAction g 68 1 0', b'vtAction g 67 1 0'),
            (b'vtPaint', b'ptr != t', b'ptr == t'),
            (b'vtPaint', b'pitch < 2560', b'pitch < 2556'),
            (b'vtPaint', b'pitch > 16384', b'pitch > 16388'),
            (b'vtPaint', b'pitch * 480', b'pitch * 479'),
            (b'vtPaint', b'stop > 2000', b'stop > 2001'),
            (b'vtPaint_line', b'y < 16', b'y <= 16'),
        ))

    def test_query(self):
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

        # Broaden the editable mask in both implementations, not in the law.
        baseline = self._valid_frame('TtyControl')
        for name, old, new in (
            ('TtyControl.form', b'diff & 11', b'diff & 15'),
            ('VtQueryPlan.form', b'(lit 0xb)) diff accept reject',
             b'(lit 0xf)) diff accept reject'),
        ):
            path = self.cwd / name
            raw = path.read_bytes()
            self.assertEqual(raw.count(old), 1, name)
            path.write_bytes(raw.replace(old, new))
        self._assert_repinned_rejected(baseline, b'vtSetChecked')

        self._check_flows('TtyControl', (
            (b'vtSet', b'input & 0x500000100', b'input & 0x500000101'),
            (b'vtSet', b'diff = diff | input', b'diff = diff + input'),
            (b'vtInfo', b's = v & 0x500000100', b's = v & 128'),
            (b'vtInfo', b's = v & 0x500000100', b's = v & 256'),
            (b'vtInfo', b's = v & 0x500000100', b's = v & 0x100000100'),
            (b'vtSet', b'input & 0x500000100', b'input & 0x400000100'),
            (b'vtInfo', b'0x0000000500000100', b'0x0000000500000101'),
            (b'vtInfo', b'v = v & 11', b'v = v & 15'),
            (b'vtPublish', b'flush != 0', b'flush == 0'),
            (b'vtPublish', b'v < boundary', b'v <= boundary'),
            (b'vtPublish', b'diff & 2', b'diff & 8'),
            (b'vtPublish', b'store64 s 1 24', b'store64 s 0 24'),
            (b'vtPublish', b'store64 s 0 48', b'store64 s 1 48'),
            (b'vtPublish', b'store64 s diff 56', b'store64 s diff 48'),
            (b'vtSet', b'userOk dst size 0', b'userOk dst size 1'),
            (b'vtSet', b'v ^ 0x500000100', b'v ^ 0x500000101'),
            (b'vtSet', b'0xbf', b'0xbe'),
            (b'vtSet', b'0x10004157f000000', b'0x4157f000000'),
            (b'vtSet', b'load64 dst 24', b'load32 dst 24'),
            (b'vtSet', b'load32 dst 32', b'load32 dst 28'),
            (b'vtSet', b'size == 36', b'size == 44'),
            (b'vtSet', b'0x960000009600', b'0x960000009601'),
            (b'vtSet', b'v ^ 0x81a', b'v ^ 0x818'),
            (b'vtSet', b'diff & 11', b'diff & 15'),
            (b'vtSet', b'vtPublish diff flush', b'vtPublish diff 0'),
            (b'vtInfo', b'vtSet dst 36 0', b'vtSet dst 36 1'),
            (b'vtInfo', b'vtSet dst 36 1', b'vtSet dst 36 0'),
            (b'vtInfo', b'vtSet dst 44 0', b'vtSet dst 36 0'),
            (b'vtInfo', b'vtSet dst 44 1', b'vtSet dst 44 0'),
            (b'vtInfo', b'load64 s 56', b'load64 s 48'),
            (b'vtInfo', b'v ^ 0x81a', b'v ^ 0x818'),
            (b'vtInfo', b'0x010004157f000000', b'0x000004157f000000'),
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
