"""Exercise the actual root implementation and its independent Form obligations.

Use private re-pins. The local positive stops at a separate stale peer; the
normal build checks the entire profile. No boot, media or device access.
"""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

if __package__:
    from .test_compiler_mtime_contract import KERNEL, law_cases, positive, source_cases
else:
    from test_compiler_mtime_contract import KERNEL, law_cases, positive, source_cases


class WritableRoot(unittest.TestCase):
    def test_repin(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            for source in KERNEL.glob('*.form'):
                shutil.copyfile(source, work / source.name)
            self.claims(work)

    def claims(self, work):
        unit = 'CowCommit'
        read = 'CowLoad'
        positive(work, read, 'ArchFlow_vrRequest', 'ArchLaw_VrRequestChecked')
        laws = ('VrIdentity', 'VrSelect', 'NsKind', 'NsImport', 'VpPath', 'VrPack')
        positive(work, unit, *('ArchLaw_' + name + 'Checked' for name in laws),
                 'ArchFlow_vrWants_scan', 'ArchFlow_vrUuid_loop', 'ArchFlow_wireSize',
                 'ArchFlow_nsStoreSlot')
        law_cases(work, read, 'RootRequest', 'PVrRequest', 'VrRequestChecked', [
            ('0x5e', '0x42'),
            ('0x5c3d647274696e69', '0x5c3d647274696e6a'),
            ('0x666d617274696e69', '0x666d617274696e6a'),
            ('0x2e78756e696c2d73', '0x2e78756e696c2d74'),
            ('0x20676d69', '0x20676d6a'), ('0x1c', '0x1d'),
            ('746f6f72', '746f6f73'), ('0x3d44', '0x3d45'),
            ('0x4a', '0x49'), ('eq s (lit 0x1)', 'eq s (lit 0x0)'),
            ('0x26', '0x27'), ('0x21', '0x20'),
        ])
        law_cases(work, unit, 'RootIdentity', 'PVrIdentity', 'VrIdentityChecked', [
            ('eq l a (high g) bad', 'eq l l (high g) bad'),
            ('eq h b (ret one) bad', 'eq h h (ret one) bad'),
            ('0x3230564e4d524f46', '0x3230564e4d524f47'),
        ])
        law_cases(work, unit, 'RootSelect', 'PVrSelect', 'VrSelectChecked', [
            ('eq ok one win bad', 'win'), ('eq ok one disk bad', 'disk'),
        ])
        law_cases(work, unit, 'RootDomain', 'PNsKind', 'NsKindChecked', [
            ('exclude dev (exclude procDir', '(exclude procDir'),
            ('exclude init', 'exclude tmp'),
        ])
        law_cases(work, unit, 'RootFlow', 'PNsImport', 'NsImportChecked', [
            ('plus path (lit 0x8)', 'plus path (lit 0x9)'),
            ('(member volume p (fun (hit : V) => eq hit (lit 0x1) (put p) (ret z)))', '(put p)'),
        ])
        bounds = [('lt n (lit 0x2)', 'lt n (lit 0x1)'), ('lt (lit 0x800) n', 'lt (lit 0x801) n')]
        law_cases(work, unit, 'RootFlow', 'PVpPath', 'VpPathChecked', bounds + [
            ('eq c (lit 0x2f)', 'eq c (lit 0x2e)'), ('member volume path', 'member path volume'),
        ])
        law_cases(work, unit, 'RootPack', 'PVrPack', 'VrPackChecked', bounds + [
            ('plus n (lit 0x1)', 'plus n (lit 0x0)'),
        ])
        source_cases(work, read, 'vrRequest', [
            ('if n != 94', 'if n != 66', 'vrRequest'),
            ('load32 cmd 24', 'load32 cmd 23', 'vrRequest'),
            ('load64 cmd 28', 'load64 cmd 0', 'vrRequest'),
            ('0x20676d69', '0x21676d69', 'vrRequest'),
        ])
        source_cases(work, unit, 'vrWants', [
            ('if n < 4 goto advance', 'if n < 3 goto advance', 'vrWants_scan'),
            ('x == 0x7772', 'x == 0x7773', 'vrWants_scan'),
        ])
        source_cases(work, unit, 'vrSelect', [
            ('if x == 2 goto prior', 'if x == 1 goto prior', 'vrSelect'),
            ('if total < 64', 'if total < 63', 'vrSelect'),
            ('if n != 0 goto bad', 'if n != 1 goto bad', 'vrSelect'),
            ('store64 live 8 8', 'store64 live 8 0', 'vrSelect'),
        ])
        source_cases(work, unit, 'vrIdentity', [
            ('x = load64 g 40', 'x = load64 g 32', 'vrIdentity'),
            ('x = load64 q 40', 'x = load64 q 32', 'vrIdentity'),
        ])
        source_cases(work, unit, 'vrPack', [
            ('0x747369737265702f', '0x7473697372657030', 'vrPack'),
            ('kCopy p path count', 'kCopy p path n', 'vrPack'),
        ])
        source_cases(work, unit, 'nsStoreSlot', [
            ('t <= 2048', 't <= 2049', 'nsStoreSlot'),
            ('t != 0 goto deny', 't == 0 goto deny', 'nsStoreSlot'),
        ])
        source_cases(work, 'Names', 'nsAdd', [
            ('call nsStoreSlot path', 'call nsStoreSlot data', 'nsAdd'),
            ('call nsReserved path', 'call nsReserved data', 'nsAdd'),
        ])
        source_cases(work, unit, 'wireSize', [('n + x', 'n + 0', 'wireSize')])
        source_cases(work, 'VolumeRead', 'volumeMount', [
            ('if node == 2 goto mounted', 'if node == 1 goto mounted', 'volumeMount'),
            ('call vrSelect total', 'call vrSelect 0', 'volumeMount'),
        ])
        source_cases(work, 'VolumeWrite', 'volumeRow', [
            ('call vrPack dst path n', 'call vrPack dst path off', 'volumeRow'),
        ])


if __name__ == '__main__':
    unittest.main()
