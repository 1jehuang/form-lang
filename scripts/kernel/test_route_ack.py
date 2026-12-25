"""Repinned Form controls for loopback configuration and ACK delivery."""
import unittest

import test_machine


class RouteAck(unittest.TestCase):
    # Borrow proof helpers without discovering the machine test suite.
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected

    def test_flows(self):
        test_machine.FormArchitecture._check_flows(self, 'IfQuery', (
            (b'rtVerdict', b'uid != 0', b'uid != 1'),
            (b'rtVerdict', b'load32 buf 20', b'load32 buf 16'),
            (b'rtVerdict', b'0xfe000802', b'0xfe000803'),
            (b'rtVerdict', b'return 17', b'return 0'),
            (b'rtEnqueue', b'c >= 3', b'c >= 4'),
            (b'rtEnqueue', b'c * 104', b'c * 96'),
            (b'rtEnqueue', b'load64 h 496', b'load64 h 432'),
            (b'rtEnqueue_echo', b'store32 p x 12', b'store32 p x 8'),
            (b'rtEnqueue_echo', b'len + 36', b'len + 32'),
            (b'rtAdvance', b'c - 1', b'c - 2'),
            (b'rtAdvance', b'h + 168', b'h + 160'),
            (b'rtAdvance', b'len > 96', b'len > 104'),
            (b'rtAdvance', b'kCopy q p x', b'kCopy q p len'),
            (b'rtRequest', b'userOk buf n 0', b'userOk buf n 1'),
            (b'rtRequest', b'x != n', b'x == n'),
            (b'rtRequest', b'n & 3', b'n & 1'),
            (b'rtRequest', b'x & 5', b'x & 1'),
        ))

    def test_request_bound(self):
        baseline = self._valid_frame('IfQuery')
        # Move both dispatch and its plan, not the independent span proof.
        for name, old, new in (
            ('IfQuery.form', 'n > 52 goto query', 'n > 56 goto query'),
            ('RtRequestPlan.form', 'lt n (lit 0x20) query (lt (lit 0x34) n query', 'lt n (lit 0x20) query (lt (lit 0x38) n query'),
        ):
            path = self.cwd / name
            text = path.read_text()
            self.assertEqual(text.count(old), 1)
            path.write_text(text.replace(old, new))
        self._assert_repinned_rejected(baseline, b'RtRequestChecked')
