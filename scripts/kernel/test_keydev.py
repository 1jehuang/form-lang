"""Host-only keyboard proof frames. Never execute the guest."""
import unittest

import test_machine


class KeyboardFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_input_stream(self):
        self._check_flows('TtyNodes', (
            (b'keyPump_scan', b's & 0x21', b's & 0x01'),
            (b'keyPump_scan', b's & 0xc0', b's & 0x80'),
            (b'keyPump_scan', b'n = n - 1', b'n = n - 2'),
            (b'keyEvent', b'127 & seq', b'255 & seq'),
            (b'keyDecode', b'127 & byte', b'255 & byte'),
            (b'keyInfo', b'0xfffffffffffffffe', b'0xffffffffffffffff'),
            (b'keyIO', b'n > 128 goto lost', b'n >= 128 goto lost'),
            (b'keyIO', b'userOk buf bytes 1', b'userOk buf bytes 0'),
            (b'keyIO', b'seen = seen + n', b'seen = seen + bytes'),
            (b'keyIO', b'seen = tail - 1', b'seen = tail - 2'),
        ))

    def test_open(self):
        self._check_flows('TtyState', (
            (b'ptyOpen', b'v = flags & 3', b'v = flags & 1'),
            (b'ptyOpen', b'store64 h p 8', b'store64 h p 16'),
        ))

    def test_descriptors(self):
        self._check_flows('Fd', (
            (b'fdDrop', b'kind == 27 goto done', b'kind == 25 goto done'),
            (b'fdIO_again', b'tmp == 27 goto keyVec', b'tmp != 27 goto keyVec'),
        ))

    def test_poll(self):
        self._check_flows('Poll', ((b'fdReady', b'kind == 27', b'kind == 25'),))
