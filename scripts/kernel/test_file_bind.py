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
        ))


if __name__ == '__main__':
    unittest.main()
