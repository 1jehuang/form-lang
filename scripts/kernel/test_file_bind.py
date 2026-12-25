"""Host-only proof frames for file bind lookup, admission and lifetime."""
import unittest

import test_machine


class FileBindFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_file_bind(self):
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
            (b'bvInherit', b'bvGroup 5', b'bvGroup 4'),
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
