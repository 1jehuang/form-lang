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
        positive(work, read, 'ArchFlow_vrParse', 'ArchLaw_VrRequestChecked')
        laws = ('VrIdentity', 'VrSelect', 'NsKind', 'NsImport', 'VpPath', 'VrPack')
        positive(work, unit, *('ArchLaw_' + name + 'Checked' for name in laws),
                 'ArchFlow_vrWants_scan', 'ArchFlow_vrUuid_loop', 'ArchFlow_wireSize',
                 'ArchFlow_nsStoreSlot')
        law_cases(work, read, 'RootRequest', 'PVrParse', 'VrRequestChecked', [
            ('eq n width', 'eq n n'),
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
        source_cases(work, read, 'vrParse', [
            ('if n != width', 'if n != n', 'vrParse'),
            ('load32 cmd 24', 'load32 cmd 23', 'vrParse'),
            ('load64 cmd 28', 'load64 cmd 0', 'vrParse'),
            ('0x20676d69', '0x21676d69', 'vrParse'),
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
            ('call vrChosen total', 'call vrChosen 0', 'volumeMount'),
        ])
        source_cases(work, 'VolumeWrite', 'volumeRow', [
            ('call vrPack dst path n', 'call vrPack dst path off', 'volumeRow'),
        ])

        positive(work, 'CowPort', 'ArchFlow_vrRequest', 'ArchLaw_VrRouteChecked',
                 'ArchFlow_vrChosen', 'ArchLaw_VrOwnerChecked', 'ArchFlow_cqEncode_scan')
        law_cases(work, 'CowPort', 'RootChoice', 'PVrRequest', 'VrRouteChecked', [
            ('path (lit 0x5e)', 'path (lit 0x42)'),
            ('path (lit 0x71)', 'path (lit 0x5e)'),
            ('named (lit 0x100)', 'named (lit 0x5)'),
            ('plain (lit 0x5)', 'plain (lit 0x100)'),
            ('eq ok one', 'eq one one'),
            ('0x71) named', '0x71) plain'),
            ('write64 dst (lit 0x10)', 'write64 dst (lit 0x8)'),
        ])
        law_cases(work, 'CowPort', 'RootChoice', 'vrOwner', 'VrOwnerChecked', [
            ('eq owner (lit 0x5)', 'eq owner (lit 0x100)'),
            ('eq owner want mounted bad', 'mounted'),
            ('read scratch (lit 0x10)', 'read scratch (lit 0x8)'),
        ])
        source_cases(work, 'CowPort', 'vrRequest', [
            ('n == 113', 'n == 94', 'vrRequest'),
            ('dst 94 suffix', 'dst 66 suffix', 'vrRequest'),
            ('dst 113 suffix', 'dst 94 suffix', 'vrRequest'),
            ('store64 dst 5 16', 'store64 dst 256 16', 'vrRequest'),
            ('store64 dst 256 16', 'store64 dst 5 16', 'vrRequest'),
        ])
        source_cases(work, 'CowPort', 'vrChosen', [
            ('call vrSelect total', 'call vrSelect 0', 'vrChosen'),
            ('owner != x', 'owner != owner', 'vrChosen'),
            ('owner != 5', 'owner != 256', 'vrChosen'),
            ('store64 x 0 8', 'store64 x 8 8', 'vrChosen'),
        ])
        source_cases(work, 'CowItems', 'ctTop', [
            ('0x1e923211', '0x1e923210', 'ctTop'),
            ('x != 64', 'x != 65', 'ctTop'),
            ('ctEqual a b 31', 'ctEqual a b 30', 'ctTop'),
        ])
        source_cases(work, 'CowRoots', 'crDirectory', [
            ('leaf 4 5 156 256', 'leaf 4 5 156 255', 'crDirectory'),
            ('leaf 13 256 144 5', 'leaf 13 256 144 6', 'crDirectory'),
        ])
        source_cases(work, 'CowRoots', 'crRoots', [
            ('g 3 5 8832', 'g 3 5 8320', 'crRoots'),
            ('g 12 256 8320', 'g 12 256 8832', 'crRoots'),
        ])
        source_cases(work, 'CowRoots', 'crChange', [
            ('next 12 256 8320', 'next 12 256 8832', 'crChange'),
        ])
        source_cases(work, 'CowPort', 'cqEncode', [
            ('plan = load64 g 8856', 'plan = load64 g 8344', 'cqEncode_scan'),
        ])
        source_cases(work, 'CowHeader', 'csRecord', [
            ('load64 g 8856', 'load64 g 8344', 'csRecord'),
        ])
        source_cases(work, 'CowHeader', 'csBackup', [
            ('call csRecord g p', 'call csRecord g dst', 'csBackup'),
        ])
        source_cases(work, 'CowHeader', 'csGeometry', [
            ('x != 256', 'x != 5', 'csGeometry'),
        ])
        source_cases(work, 'CowGeometry', 'ckAux', [
            ('b != 256', 'b != 5', 'ckAux'),
        ])
        source_cases(work, 'CowPlace', 'caRank', [
            ('p != 256', 'p != 5', 'caRank_scan'),
        ])
        source_cases(work, 'CowPlace', 'caOrder', [
            ('p != 256', 'p != 5', 'caOrder_rows'),
        ])
        source_cases(work, 'CowPlace', 'caFree', [
            ('p != 256', 'p != 5', 'caFree_scan'),
        ])
        source_cases(work, 'CowLedger', 'cxExtent', [
            ('x != 256 goto scan', 'x != 5 goto scan', 'cxExtent_data'),
        ])
        source_cases(work, 'CowLedger', 'cxFree', [
            ('ok != 256', 'ok != 5', 'cxFree'),
        ])
        source_cases(work, 'CowLoad', 'cbFetch', [
            ('ok != 256', 'ok != 5', 'cbFetch_leaf'),
            ('dst = g + 0x7c000', 'dst = g + 0x78000', 'cbFetch_leaf'),
        ])
        source_cases(work, 'CowCommit', 'cvStage', [
            ('call kCopy t p 16384', 'call kCopy t p 4096', 'cvStage'),
        ])
        source_cases(work, 'CowGraph', 'ccRuns', [
            ('len + 180224', 'len + 163840', 'ccRuns_scan'),
        ])
        source_cases(work, 'CowGraph', 'ccHeads', [
            ('call ctTop g', 'call ctTop r', 'ccHeads'),
        ])
        source_cases(work, 'Archive', 'newcBoot', [
            ('x = size >> 5', 'x = size >> 6', 'newcBoot'),
            ('len < 131072', 'len < 131071', 'newcBoot_indexName'),
            ('out + 4095', 'out + 4094', 'newcBoot_indexName'),
            ('total == x goto file', 'total != x goto file', 'newcBoot_indexName'),
            ('0xfffffffffffff000', '0xfffffffffffff800', 'newcBoot_indexName'),
        ])


if __name__ == '__main__':
    unittest.main()
