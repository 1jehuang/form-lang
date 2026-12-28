"""Offline COW publication and recovery proof-frame controls."""
import os
from pathlib import Path
import tempfile
import unittest

import test_machine


class CowCommitProofs(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def _controls(self, module, cases):
        baseline = self._valid_frame(module)
        source = self.cwd / (module + '.form')
        plan = self.cwd / (module + 'Plan.form')
        profile = self.cwd / 'Architecture.form'
        pristine = {p: p.read_bytes() for p in (source, plan, profile)}
        for segment, old, new, *law in cases:
            with self.subTest(module=module, segment=segment, replacement=new, law=law):
                raw = pristine[source]
                start = raw.index(b'\nproc ' + segment.partition(b'_')[0] + b' ')
                end = raw.index(b'\nend\n', start)
                body = raw[start:end]
                self.assertEqual(body.count(old), 1)
                declaration = b'ArchFlow_' + segment
                try:
                    source.write_bytes(raw[:start] + body.replace(old, new) + raw[end:])
                    if law:
                        # Replan the same defect without touching the independent trace.
                        declaration, before, after = law
                        self.assertEqual(pristine[plan].count(before), 1)
                        plan.write_bytes(pristine[plan].replace(before, after))
                    self._assert_repinned_rejected(baseline, declaration)
                finally:
                    for path, original in pristine.items():
                        path.write_bytes(original)
                        self.assertEqual(path.read_bytes(), original)
                    self.assertEqual(baseline[2].read_bytes(), baseline[3])

    def test_publication(self):
        fence = b'vdPost q 7 0\nif ok != 1 goto bad\n'
        self._controls('CowCommit', [
            (b'cvBody_leaf', b'load64 row 8216', b'load64 row 8200'),
            (b'cvBody_leaf', b'if i != 8', b'if i != 3'),
            (b'cvBody_leaf', b'if i != 8', b'if i != 7'),
            (b'cvPublish', b'cpPage q p 0x4000 9', b'cpPage q p 16 9'),
            (b'cvPublish', b'cpPage q spare 16 9', b'cpPage q spare 0x4000 9'),
            *((b'cvPublish', fence + tail, fence.replace(b'7', b'5') + tail)
              for tail in (b'p = g', b'store64 q 3', b'store64 q 0')),
            (b'cvPublish', b'store64 q 1 40', b'store64 q 0 40'),
            (b'cvCommit', b'load64 q 40', b'load64 q 104'),
            (b'cvPublish', b'cpPage q spare 16 9', b'cpPage q spare 17 9',
             b'CvFenceChecked', b'phase 0x3 (page q spare (lit 0x10)',
             b'phase 0x3 (page q spare (lit 0x11)'),
        ])

    def test_super_agreement(self):
        self._controls('CowLoad', [
            (b'cbPair', b'ctEqual p r 16', b'ctEqual p r 15'),
            (b'cbPair', b'ctEqual p r 4040', b'ctEqual p r 4039'),
            (b'cbPair', b'ctEqual p r 4040', b'ctEqual p r 4039',
             b'CbPairChecked', b'compare 0x38 0xfc8', b'compare 0x38 0xfc7'),
        ])

    def test_mirrors(self):
        self._controls('CowPair', [
            (b'cpWrite', b'mirror = page + 8192', b'mirror = page + 2048'),
            (b'cpWrite', b'cpNode q buf mirror 9', b'cpNode q buf page 9'),
            (b'cpRead_fetch', b'ctEqual buf tmp 16384', b'ctEqual buf tmp 4096'),
        ])

    def test_port(self):
        self._controls('CowPort', [
            (b'cqEncode', b'if phase == 2 goto backup', b'if phase == 3 goto backup'),
            # Reject overwrites of both an ordinary live block and the
            # separate system block of a writable subvolume.
            *((b'cqEncode_scan', b'if old == a goto bad\n' + follow,
               b'if old != a goto bad\n' + follow)
              for follow in (b'if extra == 0', b'plan = load64 g 8856')),
            (b'cqEncode_scan', b'if i < 9 goto scan', b'if i < 8 goto scan'),
            (b'cqEncode_scan', b'if i >= 4 goto step', b'if i >= 5 goto step'),
            (b'cqEncode_scan', b'matched:\nif hit != 1',
             b'matched:\nif hit == 1'),
            *((b'cqEncode', label + b'if hit != 1', label + b'if hit == 1')
              for label in (b'dataread:\nhit = call cqData g page phase\n',
                            b'datawrite:\nhit = call cqData g page phase\n')),
        ])
