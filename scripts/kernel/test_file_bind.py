"""Host-only proof frames for file bind lookup, admission and lifetime."""
import unittest

import test_machine


class FileBindFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_writable_destination(self):
        self._check_flows('ApiMount', (
            (b'bvEligible', b'destination:\nif v != 0', b'destination:\nif v != 4'),
            (b'bvEligible', b'ino > limit goto writable', b'ino >= limit goto writable'),
            (b'bvEligible', b'writable:\nif cap == 0', b'writable:\nif cap == 1'),
            (b'bvEligible', b'cap > 67108864 goto bad\nv = load64', b'cap > 67108865 goto bad\nv = load64'),
            (b'bvEligible', b'acRam v', b'acRam cap'),
            (b'bvEligible', b'acRam v\nif v != 1', b'acRam v\nif v == 1'),
            (b'bvEligible', b'nsReserved path\nif v != 0 goto bad\ns =', b'nsReserved path\nif v == 0 goto bad\ns ='),
            (b'bvEligible', b's = load64 entry 56', b's = load64 entry 48'),
            (b'bvEligible', b'v = load64 s 56', b'v = load64 s 48'),
            (b'bvEligible', b's = path + 1', b's = path + 2'),
            (b'bvEligible', b'if v == 0 goto bad\nscan:', b'if v == 0 goto yes\nscan:'),
            (b'bvEligible_scan', b'v == 47 goto bad', b'v == 47 goto yes'),
            (b'bvEligible_scan', b's = s + 1', b's = s + 2'),
            (b'bvSimple_scan', b'i < 256', b'i < 257'),
        ))

    def test_writable_veto(self):
        # Reverse the RAM decision on both sides of flow equality.
        baseline = self._valid_frame('ApiMount')
        for name, old, new in (
            ('ApiMount', b'acRam v\nif v != 1', b'acRam v\nif v == 1'),
            ('BindViewFlow', b'eq ok one allowed no))))', b'eq ok one no allowed))))'),
        ):
            path = self.cwd / (name + '.form')
            raw = path.read_bytes()
            self.assertEqual(raw.count(old), 1, name)
            path.write_bytes(raw.replace(old, new))
        self._assert_repinned_rejected(baseline, b'BVVetoChecked')

    def test_file_bind(self):
        self._check_flows('TreeOpen', (
            (b'bvInherit', b'bvGroup 5', b'bvGroup 4'),
        ))
        self._check_flows('ApiMount', (
            (b'mtMount', b'uid != 0 goto fail', b'uid == 0 goto fail'),
            (b'mtMount', b'flags & 0x1e1000', b'flags & 0x1e0000'),
            (b'bvOperation', b'bvEligible source 1', b'bvEligible source 0'),
            (b'bvEligible', b'v != 0x8000', b'v != 0x4000'),
            (b'bvEligible', b'v != 4 goto bad', b'v != 3 goto bad'),
            (b'bvSimple_scan', b'c == 92 goto no', b'c == 92 goto yes'),
            (b'bvSlot', b'minor > 24', b'minor > 25'),
            (b'bvName', b'entry = load64 p 8', b'entry = load64 p 16'),
            (b'bvOpen', b'bvMark desc minor', b'bvMark desc 0'),
            (b'bvUmount', b'v != 0 goto detach', b'v == 0 goto detach'),
            (b'bvAttach_scan', b'old = load64 p 8', b'old = load64 p 0'),
            (b'bvOperation', b'flags == 0x1020', b'flags == 0x1022'),
            (b'bvOperation', b'flags == 0x1021', b'flags == 0x1023'),
            (b'bvOperation', b'v = flags & 1', b'v = flags & 2'),
            (b'bvRemount', b'id < 9', b'id < 8'),
            (b'bvRemount', b'id > 24', b'id > 25'),
            (b'bvWriters_scan', b'value & 3', b'value & 1'),
            (b'bvWriters_scan', b'tag != minor', b'tag == minor'),
            (b'bvWriters_scan', b'i < 256', b'i < 255'),
            (b'bvRemount', b'if v != 0 goto busy', b'if v == 0 goto busy'),
            (b'bvRemount', b'0 -% 16', b'0 -% 22'),
            (b'bvRemount', b'store8 p ro', b'store8 p ro\nstore8 p ro'),
            (b'bvRemount', b'store8 p ro', b'store8 p 0'),
            (b'bvRemount', b'v = call bvTouch', b'v = call bvTouch\nv = call bvTouch'),
            (b'bvReadOnly', b'p = p + minor', b'p = p + 9'),
            (b'bvReadOnly', b'minor > 24', b'minor > 23'),
        ))


if __name__ == '__main__':
    unittest.main()
