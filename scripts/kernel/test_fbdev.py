"""Host-only framebuffer proof frames. Never execute the guest."""
import unittest

import test_machine


class FramebufferFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_admission_and_transfer(self):
        self._check_flows('TtyNodes', (
            (b'fbAdmit', b't != 0x80000000', b't != 0x80001000'),
            (b'fbAdmit', b'pitch < t', b'pitch > t'),
            (b'fbAdmit', b'size > 0x1000000', b'size > 0x2000000'),
            (b'fbInfo', b'userOk dst 160 1', b'userOk dst 160 0'),
            (b'fbIO', b'off = pos', b'off = count'),
            (b'fbIO', b'off >= size', b'off > size'),
            (b'fbIO', b'count = left', b'count = size'),
            (b'fbIO', b'kCopy p buf count', b'kCopy buf p count'),
            (b'fbIO', b'userOk buf count 1', b'userOk buf count 0'),
            (b'fbIO', b'pos != 0xffffffffffffffff goto done', b'pos == 0xffffffffffffffff goto done'),
        ))

    def test_descriptors(self):
        self._check_flows('Fd', (
            (b'fdDrop', b'kind == 26 goto done', b'kind == 25 goto done'),
            (b'fdIO_dispatch', b'kind == 26 goto pixels', b'kind != 26 goto pixels'),
            (b'fdIO_again', b'tmp == 26 goto frameVec', b'tmp != 26 goto frameVec'),
            (b'fdIO_dispatch', b'fbIO desc buf count writing pos', b'fbIO desc buf count writing count'),
            (b'fdIO_again', b'fbIO desc base count writing pos', b'fbIO desc vec count writing pos'),
            (b'fdCall_lookup', b'kind == 26 goto fileSeek', b'kind == 25 goto fileSeek'),
            (b'fdCall_controlIO', b'call fbInfo b c', b'call fbInfo b b'),
        ))

    def test_epoll(self):
        self._check_flows('Event', ((b'evCtl', b'kind == 26', b'kind == 25'),))

    def test_boot(self):
        self._check_flows('Supervisor', ((b'bootCommand', b'call fbAdmit info', b'call fbAdmit base'),))

    def test_poll(self):
        self._check_flows('Poll', ((b'fdReady', b'kind == 26', b'kind == 25'),))


if __name__ == '__main__':
    unittest.main()
