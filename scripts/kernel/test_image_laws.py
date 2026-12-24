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
             'if value != 0x524942414d524f46 goto bad', 'if value != 0x534942414d524f46 goto bad',
             'eq tag (lit 0x524942414d524f46) image bad', 'eq tag (lit 0x534942414d524f46) image bad'),
            ('Archive', 'ArchiveFormat', b'ImageChoiceChecked',
             'files:\nreturn 1\nbad:\nreturn 0', 'files:\nreturn 1\nbad:\nreturn 1',
             'let bad := ret (lit 0x0);', 'let bad := ret (lit 0x1);'),
            ('Archive', 'ArchiveFormat', b'ownerChecked',
             'if tag != 0x524942414d524f46 goto ordinary', 'if tag != 0x324942414d524f46 goto ordinary',
             'eq tag (lit 0x524942414d524f46) (ret z)', 'eq tag (lit 0x324942414d524f46) (ret z)'),
            ('Archive', 'ArchiveFormat', b'ownerChecked',
             'ordinary:\nreturn 1000', 'ordinary:\nreturn 0',
             'let fallback := ret (lit 0x3e8);', 'let fallback := ret z;'),
            ('Archive', 'ArchiveFormat', b'ownerChecked',
             'if ptr == 0 goto ordinary', 'if ptr == 1 goto ordinary',
             'eq ptr z fallback', 'eq ptr (lit 0x1) fallback'),
            ('Linux', 'LinuxFlow', b'ownerRoute',
             'if op == Gate_caller goto caller', 'if op == Gate_parent goto caller',
             'route 0x1d (ownerID done)', 'route 0x1c (ownerID done)'),
            ('Stack', 'StackFlow', b'auxChecked',
             'store64 aux size 152', 'store64 aux size 136',
             'pair (lit 0x90) (lit 0x98)', 'pair (lit 0x90) (lit 0x88)'),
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
