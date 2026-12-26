"""Offline VT admission and descriptor proof-frame regressions."""
import unittest

import test_machine


class VirtualTerminalFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_nodes(self):
        self._check_flows('TtyNodes', (
            (b'ptyNodes', b'vtAlias\nv = call nsAdd p 0x2180', b'vtAlias\nv = call nsAdd p 0x21b6'),
            (b'ptyNodes', b'vtFirst\nv = call nsAdd p 0x2180', b'vtFirst\nv = call nsAdd p 0x21b6'),
            (b'ptyDev', b'return 0x400', b'return 0x401'),
            (b'ptyDev', b'return 0x401', b'return 0x400'),
        ))

    def test_open(self):
        self._check_flows('TtyState', (
            (b'ptyOpen', b'vtAlias\nif h == p goto virtual', b'vtAlias\nif h == p goto keyboard'),
            (b'ptyOpen', b'vtFirst\nif h == p goto virtual', b'vtFirst\nif h == p goto keyboard'),
            (b'ptyOpen', b'output != 0 goto denied', b'output == 0 goto denied'),
            (b'ptyOpen', b'flags 0x1e', b'flags 0x1b'),
            (b'ptyOpen', b'v != num goto result\np = call vtStart', b'v == num goto result\np = call vtStart'),
        ))

    def test_descriptors(self):
        self._check_flows('Fd', (
            (b'fdDrop', b'kind == 30 goto done', b'kind == 27 goto done'),
            (b'fdIO_dispatch', b'kind == 30 goto terminal\nif kind == 27 goto keyboard',
             b'kind != 30 goto terminal\nif kind == 27 goto keyboard'),
            (b'fdIO_dispatch', b'vtIO desc buf count writing pos', b'vtIO desc buf count writing count'),
            (b'fdIO_again', b'tmp == 30 goto terminalVec', b'tmp != 30 goto terminalVec'),
            (b'fdIO_again', b'vtIO desc base count writing pos', b'vtIO desc vec count writing pos'),
            (b'fdCall_lookup', b'kind == 30 goto pipe', b'kind != 30 goto pipe'),
            (b'fdCall_controlIO', b'kind == 30 goto terminal', b'kind != 30 goto terminal'),
            (b'fdCall_controlIO', b'call vtInfo b c', b'call vtInfo b b'),
        ))

    def test_poll(self):
        self._check_flows('Poll', (
            (b'fdReady', b'kind == 30 goto terminal', b'kind != 30 goto terminal'),
            (b'fdReady', b'call vtReady desc', b'call vtReady kind'),
        ))

    def test_transfer(self):
        self._check_flows('Device', (
            (b'fdTransfer', b'kind == 30 goto detached', b'kind == 30 goto legacyTransfer'),
        ))


if __name__ == '__main__':
    unittest.main()
