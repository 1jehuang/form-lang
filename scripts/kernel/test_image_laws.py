"""Change the implementation and its reflected plan, not the independent law."""
import os
from pathlib import Path
import tempfile
import unittest

import test_machine


class ImageLaws(unittest.TestCase):
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def test_repinned(self):
        cases = (
            ('Archive', 'ArchiveFormat', b'ImageChoiceChecked',
             'if value != 1 goto bad', 'if value != 2 goto bad',
             'eq count one (ret (lit 0x2)) bad', 'eq count (lit 0x2) (ret (lit 0x2)) bad'),
            ('Names', 'NamesFlow', b'ImageStopChecked',
             'v = call rdBoot\nif v == 0 goto bad', 'v = call rdBoot',
             'requireNode mode (jfileLoop', '(jfileLoop'),
            ('Ramdisk', 'RamdiskFlow', b'RdProgressChecked',
             'if step > left goto bad', 'if step < left goto bad',
             'lt left step bad', 'lt step left bad'),
            ('Ramdisk', 'RamdiskFlow', b'RdBootReceiptChecked',
             'if v != 1 goto bad\nreturn 2', 'if v != 0 goto bad\nreturn 2',
             'eq ok one (ret two) bad', 'eq ok z (ret two) bad'),
            ('Ramdisk', 'RamdiskFlow', b'RdInstallChecked',
             'if v <= floor goto existing', 'if v >= floor goto existing',
             'lt floor id', 'lt id floor'),
            ('Ramdisk', 'RamdiskFlow', b'RdInstallChecked',
             'if v != 1 goto bad\nnode = call fsLinkNode', 'if v != 0 goto bad\nnode = call fsLinkNode',
             'eq ok one (link path target size ret) bad', 'eq ok z (link path target size ret) bad'),
            ('Ramdisk', 'RamdiskFlow', b'ImageStreamChecked',
             'trailer:\nif size != 0 goto bad', 'trailer:\nif size != 1 goto bad',
             'eq size z (padding next rest ret) bad', 'eq size one (padding next rest ret) bad'),
            ('Ramdisk', 'RamdiskFlow', b'ImageStreamChecked',
             'bytes = bytes - n', 'bytes = bytes - 1',
             '(sat bytes n) (sat count one)', '(sat bytes one) (sat count one)'),
        )
        for module, flow, law, before, after, plan, changed in cases:
            with self.subTest(law=law, change=after):
                baseline = self._valid_frame(module)
                for name, old, new in [(module, before, after), (flow, plan, changed)]:
                    path = self.cwd / (name + '.form')
                    text = path.read_text()
                    self.assertEqual(text.count(old), 1)
                    path.write_text(text.replace(old, new))
                self._assert_repinned_rejected(baseline, law)


if __name__ == '__main__':
    unittest.main()
