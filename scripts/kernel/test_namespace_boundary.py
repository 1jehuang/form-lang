"""Replanning nsInside must not bypass its component boundary law."""
from pathlib import Path
import tempfile
import unittest

import test_machine


class NamespaceBoundary(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_replanned_boundary(self):
        for old, new, plan, changed in [
            ('if a != b goto no', 'if a != b goto yes', 'path one)) no', 'path one)) yes'),
            ('if b == 47 goto yes', 'if b == 46 goto yes', 'lit 0x2f', 'lit 0x2e'),
            ('if b == 0 goto yes', 'if b == 1 goto yes', 'eq b z yes', 'eq b one yes'),
        ]:
            with self.subTest(change=new), tempfile.TemporaryDirectory() as tmp:
                self.cwd = Path(tmp)
                baseline = self._valid_frame('Names')
                for file, marker, before, after in [
                    ('Names.form', 'proc nsInside dir path', old, new),
                    ('NamesFlow.form', 'def Plan_nsInside_loop ', plan, changed),
                ]:
                    path = self.cwd / file
                    front, sep, tail = path.read_text().partition(marker)
                    self.assertIn(before, tail.split('\n\n')[0])
                    path.write_text(front + sep + tail.replace(before, after, 1))
                self._assert_repinned_rejected(baseline, b'NamespaceBoundaryChecked')
