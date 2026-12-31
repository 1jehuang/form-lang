"""Host-only framebuffer proof frames. Never execute the guest."""
import unittest

import test_machine


class FramebufferFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_admission_and_transfer(self):
        # Cache only the pristine export keyed by all Form inputs and checker.
        self.healthy_outputs = {}
        for law, proc, bad_proc, plan, bad_plan in (
            (b'FBWidthChecked', b'if t > 52 goto bad', b'if t > 53 goto bad',
             b'lt (lit 0x34) bits bad (', b'lt (lit 0x35) bits bad ('),
            (b'FBRunsChecked', b'bits = bits + 4096', b'bits = bits + 8192',
             b'plus bits (lit 0x1000)', b'plus bits (lit 0x2000)'),
            (b'FBOrderChecked', b'store64 slot table\ncall kFlush', b'call kFlush\nstore64 slot table',
             b'write slot (lit 0x0) (ptr frame) (flush (fun (d : V) => ret va))',
             b'flush (fun (d : V) => write slot (lit 0x0) (ptr frame) (ret va))'),
        ):
            with self.subTest(law=law):
                baseline = self._valid_frame('TtyNodes')
                for name, old, new in (('TtyNodes.form', proc, bad_proc),
                                       ('FbMapPlan.form', plan, bad_plan)):
                    path = self.cwd / name
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(old), 1, name)
                    path.write_bytes(raw.replace(old, new))
                self._assert_repinned_rejected(baseline, law)

        self._check_flows('TtyNodes', (
            (b'fbAddress', b'bar < 0x80000000', b'bar < 0x40000000'),
            (b'fbAddress', b'stop > 0xc0000000', b'stop > 0xc0001000'),
            (b'fbAddress', b'stop > 0xe0000000', b'stop > 0xe0001000'),
            (b'fbAddress', b'bar >= 0x10000000000', b'bar >= 0x10000001000'),
            (b'fbAddress', b'stop > 0x10000000000', b'stop > 0x10000001000'),
            (b'fbMap', b'base > 0x80000000', b'base > 0xb4000000'),
            (b'fbMap', b'base + 0x40000000', b'base + 0xc000000'),
            (b'fbMap', b'load64 info 240', b'load64 info 232'),
            (b'fbMap', b't < 36', b't < 35'),
            (b'fbMap', b't > 52', b't > 53'),
            (b'fbMap', b'1 << t', b'1 << 52'),
            (b'fbMap', b'count = bar + size', b'count = bar + 1'),
            (b'fbMap', b'count > t goto bad', b'count >= t goto bad'),
            (b'fbAdmit', b'base > 0x80000000', b'base > 0xb4000000'),
            (b'fbAdmit', b'base + 0x40000000', b'base + 0xc000000'),
            (b'fbAdmit', b'call fbMap info bar size', b'call fbMap bar bar size'),
            (b'fbSlot', b'p = p + 24', b'p = p + 16'),
            (b'fbMap', b'size + 4095', b'size + 4094'),
            (b'fbMap', b'count + 511', b'count + 510'),
            (b'fbMap', b'count > 8640', b'count > 8641'),
            (b'fbMap', b'words > 17', b'words > 18'),
            (b'fbMap', b'store64 slot table\ncall kFlush', b'call kFlush\nstore64 slot table'),
            (b'fbAdmit', b'0x0800080808100120', b'0x0800080808080120'),
            (b'fbAdmit', b'0x0810080808000120', b'0x0810080808080120'),
            (b'fbAdmit', b'store64 state fmt 48\nstore64 state ptr',
             b'store64 state ptr\nstore64 state fmt 48'),
            (b'fbAdmit', b'pitch < t', b'pitch > t'),
            (b'fbAddress', b'size > 0x21c0000', b'size > 0x21c1000'),
            (b'fbInfo', b'fmt >> 16', b'fmt >> 48'),
            (b'fbInfo', b'fmt >> 48', b'fmt >> 16'),
            # Linux smem_start [16,24) must be cleared and never filled with the BAR.
            (b'fbInfo', b'kZero dst 80', b'kZero dst 16'),
            (b'fbInfo', b'kZero dst 80', b'kZero dst 80\nt = load64 state 40\nstore64 dst t 16'),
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
        self._check_flows('Supervisor', (
            (b'bootCommand', b'base > 0x80000000', b'base > 0xb4000000'),
            (b'bootCommand', b'base + 0x3ff00000', b'base + 0xbf00000'),
            (b'bootCommand', b'call fbAdmit info', b'call fbAdmit base'),
        ))

    def test_poll(self):
        self._check_flows('Poll', ((b'fdReady', b'kind == 26', b'kind == 25'),))


if __name__ == '__main__':
    unittest.main()
