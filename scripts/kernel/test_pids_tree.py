"""Source and coordinated plan mutations for the GroupMake transaction."""
from pathlib import Path
import tempfile
import unittest

import test_machine


class PidsTree(unittest.TestCase):
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected

    def test_group_make(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        baseline = self._valid_frame('GroupMake')
        profile = self.cwd / 'Architecture.form'
        pins = profile.read_bytes()
        source = self.cwd / 'GroupMake.form'
        original = source.read_text()
        cases = (
            ('cgToggle', 'on > 1', 'on > 2'),
            ('cgToggle', 'load64 row 48', 'load64 row 56'),
            ('cgFill', 'cgS\nv = call cgPut cell n suffix 0x81a4',
             'cgS\nv = call cgPut cell n suffix 0x8124'),
            ('cgExpose', 'row + 56', 'row + 48'),
            ('cgExpose', 'path 0x8124', 'path 0x81a4'),
            ('cgAttach', 'store64 m 0 8', 'store64 m 1 8'),
            ('cgAttach', '4194305', '0'),
            ('cgAttach', 'load64 m 8', 'load64 m 16'),
            ('cgApply_scan', 'x != row', 'x == row'),
            ('cgApply_scan', 'x != 0 goto fail', 'x == 0 goto fail'),
            ('cgApply_scan', '4194305', '1'),
            ('cgHide_walk', 'store64 node 0', 'store64 node 1'),
            ('cgHide_walk', 'store64 cell 0', 'store64 cell node'),
            ('cgToggle', 'cgApply row 2', 'cgApply row 1'),
            ('cgToggle', 'cgApply row 0\nreturn', 'cgApply row 1\nreturn'),
            ('cgToggle', 'x != 0 goto commit', 'x == 0 goto commit'),
            ('cgToggle', 'store64 m on 8', 'store64 m on 16'),
            ('cgMake', 'cgFill row dir n parent', 'cgFill row dir n row'),
            ('cgMake', 'store64 slot 1', 'store64 slot 0'),
        )
        for segment, old, new in cases:
            with self.subTest(segment=segment, mutation=old):
                profile.write_bytes(pins)
                start = original.index('proc ' + segment.partition('_')[0] + ' ')
                end = original.index('\nend\n', start)
                body = original[start:end]
                self.assertEqual(body.count(old), 1)
                source.write_text(original[:start] + body.replace(old, new) + original[end:])
                self._assert_repinned_rejected(baseline, b'ArchFlow_' + segment.encode())

        # The flow now agrees with the broken implementation. Only the
        # independent fill contract still requires the actual parent.
        with self.subTest(law='GMFillOk'):
            profile.write_bytes(pins)
            source.write_text(original)
            for path in (source, self.cwd / 'GroupMakeFlow.form'):
                text = path.read_text()
                old = ('call ' if path == source else '') + 'cgAttach row parent'
                self.assertEqual(text.count(old), 1)
                path.write_text(text.replace(old, old.replace('parent', 'row')))
            self._assert_repinned_rejected(baseline, b'GMFillOk')
