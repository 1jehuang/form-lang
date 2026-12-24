"""Repinning sender identity changes must not authorize a stale or forged UID."""
import os
from pathlib import Path
import tempfile
import unittest

from mutation_plan import check_dispatch

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class RootSignals(unittest.TestCase):
    def test_repinned_identity(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        check_dispatch(self, HERE, FORM, (
            ('Pending', 'Pending', 'signalQueued_fields', 'QueueUid',
             'if uid != ok goto unsupported', 'if uid != 1000 goto unsupported',
             'eq uid actual', 'eq uid (lit 0x3e8)'),
            ('Pending', 'Pending', 'signalQueued_fields', 'QueueUid',
             'uid = load32 info 20', 'uid = load32 info 16',
             'read32 info (lit 0x14) (fun (uid', 'read32 info (lit 0x10) (fun (uid'),
            ('Pending', 'Pending', 'signalQueued_fields', 'QueueUid',
             'if sender != ok goto unsupported', 'if sender != uid goto unsupported',
             'eq sender own (publish sender)', 'eq sender uid (publish sender)'),
            ('Pending', 'Pending', 'signalConsume_copy', 'ConsumeUid',
             'store32 info ok 20', 'store32 info 1000 20',
             'write32 info (lit 0x14) actual', 'write32 info (lit 0x14) (lit 0x3e8)'),
            ('Pending', 'Pending', 'signalConsume_copy', 'ConsumeUid',
             'if code == 128 goto done', 'if code == 127 goto done',
             'eq code (lit 0x80) done', 'eq code (lit 0x7f) done'),
            ('Delivery', 'Delivery', 'deliverFrame_layoutFrame', 'FrameUid',
             'store32 info v 20', 'store32 info 1000 20',
             'w32 info (lit 0x14) actual', 'w32 info (lit 0x14) (lit 0x3e8)'),
            ('Delivery', 'Delivery', 'deliverFrame_layoutFrame', 'FrameUid',
             'if sig == 17 goto sent', 'if sig == 18 goto sent',
             'eq sig (lit 0x11) yes no', 'eq sig (lit 0x12) yes no'),
            ('Delivery', 'Delivery', 'deliverFrame_layoutFrame', 'FrameUid',
             'if code > 0x7fffffff goto sent', 'if code > 0x7ffffffe goto sent',
             'lt (lit 0x7fffffff) code sent (child sent fault))))', 'lt (lit 0x7ffffffe) code sent (child sent fault))))'),
            ('Delivery', 'Delivery', 'deliverFrame_layoutFrame', 'FrameUid',
             'if code == 0 goto sent', 'if code == 1 goto sent',
             '(eq code z sent', '(eq code (lit 0x1) sent'),
            ('SignalFD', 'SignalFD', 'sdCopy', 'FdUid',
             'store32 buf p 16', 'store32 buf 1000 16',
             'write32 buf (lit 0x10) actual', 'write32 buf (lit 0x10) (lit 0x3e8)'),
            ('SignalFD', 'SignalFD', 'sdCopy', 'FdUid',
             'if code == 128 goto done', 'if code == 127 goto done',
             'eq code n done fields', 'eq code (lit 0x7f) done fields'),
            ('Wait', 'Wait', 'waitCall_status', 'ChildUid',
             'store32 out value 20', 'store32 out 1000 20',
             'put (lit 0x14) actual', 'put (lit 0x14) (lit 0x3e8)'),
            ('Wait', 'Wait', 'waitCall_status', 'ChildUid',
             'if nr == 247 goto info', 'if nr == 246 goto info',
             'eq nr (lit 0xf7) (eq out z (consume z)', 'eq nr (lit 0xf6) (eq out z (consume z)'),
            ('Wait', 'Wait', 'waitCall_status', 'ChildUid',
             'if out == 0 goto consume\ncall kZero out 128', 'if out == 1 goto consume\ncall kZero out 128',
             'eq out z (consume z) info', 'eq out (lit 0x1) (consume z) info'),
        ))


if __name__ == '__main__':
    unittest.main()
