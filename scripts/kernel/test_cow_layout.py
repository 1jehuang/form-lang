"""Offline COW layout proof controls: python3 -B -m unittest test_cow_layout."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine


class CowLayoutProofs(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    @classmethod
    def setUpClass(cls):
        cls.healthy_outputs = {}
        cls.addClassCleanup(cls.healthy_outputs.clear)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def _reject(self, root, cases):
        baseline = self._valid_frame(root)
        profile = self.cwd / 'Architecture.form'
        for segment, old, new, *plan in cases:
            with self.subTest(root=root, segment=segment, old=old):
                edits = [(root, old, new)]
                if plan:
                    edits.append((root + 'Plan', *plan))
                    declaration = segment
                else:
                    declaration = 'ArchFlow_' + segment
                originals = {profile: profile.read_bytes()}
                try:
                    for module, before, after in edits:
                        path = self.cwd / (module + '.form')
                        raw = originals[path] = path.read_bytes()
                        self.assertEqual(raw.count(before.encode()), 1, before)
                        path.write_bytes(raw.replace(before.encode(), after.encode()))
                    self._assert_repinned_rejected(baseline, declaration.encode())
                finally:
                    for path, raw in originals.items():
                        path.write_bytes(raw)
                        self.assertEqual(path.read_bytes(), raw)

    def test_cow_arena(self):
        # Check the arithmetic itself, independently of each implementation edge.
        for name in ('Words.form', 'CowArena.form', 'CowArenaBounds.form'):
            (self.cwd / name).write_bytes(Path(__file__).with_name(name).read_bytes())
        arena = self.cwd / 'CowArena.form'
        original = arena.read_bytes()

        def check():
            return subprocess.run([test_machine.machine.ROOT / 'form', '--check',
                                   'CowArenaBounds.form'], cwd=self.cwd,
                                  capture_output=True, timeout=60)

        result = check()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'checked cawChecked by term', result.stdout.splitlines())
        self.assertIn(b'checked cawAttrChecked by term', result.stdout.splitlines())
        self.assertIn(b'checked cawCapacityChecked by term', result.stdout.splitlines())
        for old, new in ((b'0x3c0000', b'0x3c1000'), (b'0x440000', b'0x43f000'),
                         (b'0x880000', b'0x87f000'), (b'0x10c0000', b'0x10bf000'),
                         (b'0x1140000', b'0x113f000'), (b'0x3ec000', b'0x3ed000')):
            with self.subTest(limit=old):
                self.assertEqual(original.count(old), 1)
                arena.write_bytes(original.replace(old, new))
                result = check()
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertRegex(result.stderr, rb'\ACowArenaBounds\.form:[0-9]+: declaration '
                                 rb'cawCapacityChecked failed type checking\n\Z')
        for old, new in ((b'0xaa', b'0xa9'), (b'0x111d', b'0x111c'), (b'0x1000', b'0x1001')):
            with self.subTest(literal=old):
                self.assertEqual(original.count(old), 1)
                arena.write_bytes(original.replace(old, new))
                result = check()
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertTrue(result.stderr.endswith(
                    b'declaration cawAttrChecked failed type checking\n'), result.stderr)
        for changes in (((b'0x43800', b'0x43801'),),
                        ((b'0x4800', b'0x47ff'),),
                        ((b'0x800\n', b'0x801\n'),),
                        ((b'0x7ff', b'0x800'),),
                        ((b'0x808', b'0x809'),),
                        ((b'0x809', b'0x808'),),
                        ((b'0x840', b'0x83f'),),
                        ((b'0x20', b'0x21'), (b'0xa2', b'0xa7'))):
            with self.subTest(changes=changes):
                altered = original
                for before, after in changes:
                    self.assertEqual(altered.count(before), 1)
                    altered = altered.replace(before, after)
                arena.write_bytes(altered)
                result = check()
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertTrue(result.stderr.endswith(
                    b'declaration cawChecked failed type checking\n'), result.stderr)

    def test_cow_stripe_geometry(self):
        self._reject('CowGeometry', [
            ('ckPhysicalVetoChecked', 'if x != physical', 'if x != 0',
             'eq result offset (', 'eq result (lit 0x0) ('),
            ('ckStripe', 'v = g + 267', 'v = g + 268'),
            ('ckMap', 'if x != stripes', 'if x == stripes'),
        ])

    def test_cow_owner_fields(self):
        self._reject('CowInline', [
            ('ciRead', 'store64 b 0 8', 'store64 b 1 8'),
            ('ciRead_scan', 'ciFile p r j b n', 'ciFile p r j b j'),
            ('ciFile_shape', 'ciAttrs p r j b row', 'ciAttrs p r j b j'),
            ('ciRead', 'if 170 < total', 'if 171 < total'),
            ('ciRead', 'if 170 < total', 'if 162 < total'),
            ('ciRead', 'load64 root 44', 'load64 root 40'),
            ('ciFile_shape', 'store32 r x 76', 'store32 r x 72'),
            ('ciFile_shape', 'store32 r x 92', 'store32 r x 76'),
            ('ciFile_shape', 'if x == 0xffffffff goto bad\nstore32 r x 92',
             'if x == 0xfffffffe goto bad\nstore32 r x 92'),
        ])
        self._reject('CowRecords', [
            ('cuShape', 'load32 times 12', 'load32 times 28'),
            ('cuShape', 'load32 times 24', 'load64 times 24'),
        ])
        self._reject('CowEmit', [
            ('coXOwner_scan', 'ctEqual path name n', 'ctEqual path name x'),
            ('coXPick_scan', 'if h == limit goto bad', 'if h == limit goto skip'),
            ('coXItem', 'len = n + 30\nlen = len + size', 'len = n + 29\nlen = len + size'),
            ('coXItem', 'ctPut p id 24 h len', 'ctPut p id 23 h len'),
            ('coXItem', 'store16 q size 25', 'store16 q size 27'),
            ('coXItem', 'store16 q n 27\nstore8 q 8 29', 'store16 q n 25\nstore8 q 8 29'),
            ('coXItem', 'src = a + 280', 'src = a + 281'),
            ('coXEmit_scan', 'if floor == 0 goto bad', 'if floor == 0 goto done'),
            ('coBody', 'call coXEmit p r next id', 'call coXEmit p r next size'),
            ('coInode', 'store32 q x 48', 'store32 q x 44'),
            ('CoOwnersChecked', 'store32 q x 44', 'store32 q x 48',
             'wr q (lit 0x2c) uid', 'wr q (lit 0x30) uid'),
        ])

    def test_cow_record_capacity(self):
        self._reject('CowRecords', [
            ('cuShape', 'if size > 0x3c0000', 'if size > 0x3c0001'),
            ('cuDecode', 'ciHash base ok', 'ciHash name ok'),
            ('cuDecode', 'if size == 0 goto save', 'if size == 1 goto save'),
            ('CuDirChecked', 'if mode > 0x41ff goto bad', 'if mode > 0x4200 goto bad',
             'lt (lit 0x41ff) mode (ret (lit 0x0)) (ret (lit 0x1)))\n\ndef CuDirLaw',
             'lt (lit 0x4200) mode (ret (lit 0x0)) (ret (lit 0x1)))\n\ndef CuDirLaw'),
            ('cuDecode', 'if span > left', 'if span >= left'),
            ('cuDecode', 'name = h + 65', 'name = h + 64'),
            ('cuParent', 'p = call cuFind b len name', 'p = call cuFind b base name'),
            ('cuImport', 'r = g + 0x45000', 'r = g + 0x43800'),
            ('cuImport', 'b = g + 0x43800', 'b = g + 0x43000'),
            ('cuImport', 'if v > 32', 'if v > 33'),
            ('cuImport_again', 'if v >= 32', 'if v >= 33'),
            ('cuImport_again', 'v = call ctZero h 56', 'v = call ctZero h 55'),
            # The shared span proof sees a coordinated header change before
            # any of its three concrete payload-size specializations.
            ('cuBoundChecked', 'span = len + 65', 'span = len + 66',
             'ret (plus (plus len (lit 0x41)) size)', 'ret (plus (plus len (lit 0x42)) size)'),
            ('CuSizeChecked', 'span = len + 65', 'span = len + 64',
             'def CuSizeLaw : Prop := CuSpanBound 0x800 0x1040',
             'def CuSizeLaw : Prop := CuSpanBound 0x800 0x103f'),
            ('CuRunSizeChecked', 'span = len + 65', 'span = len + 64',
             'def CuRunSizeLaw : Prop := CuSpanBound 0x20000 0x20840',
             'def CuRunSizeLaw : Prop := CuSpanBound 0x20000 0x2083f'),
            ('CuFileSizeChecked', 'span = len + 65', 'span = len + 64',
             'def CuFileSizeLaw : Prop := CuSpanBound cawLimit cawFileSpan',
             'def CuFileSizeLaw : Prop := CuSpanBound cawLimit 0x3c083f'),
            ('cuShape', 'if size > 2048', 'if size > 2049'),
            ('cuExport', 'if left > 32', 'if left > 33'),
            ('cuExport_again', 'if n > room', 'if n >= room'),
            ('CuRoomChecked', 'if span > room', 'if span < room',
             'lt room n bad (put n)', 'lt n room bad (put n)'),
            ('CuRelayChecked', 'if off > 0x3fffc8', 'if off > 0x3fffc9',
             'lt limit off bad body', 'lt (lit 0x3fffc9) off bad body'),
            ('cuWrite', 'if len > 2047', 'if len > 2048'),
            ('cuWrite', 'if len > 2047', 'if len > 255'),
            ('cuDecode', 'if len > 2056', 'if len > 2057'),
            ('cuDecode', 'if len > 2056', 'if len > 264'),
        ])

    def test_cow_generation_ledger(self):
        self._reject('CowLedger', [
            ('cxExtent', 'if 32 < n', 'if 33 < n'),
            ('cxSpace', 'if n > 32', 'if n > 33'),
            ('cxExtent_data', 'ctPut p a 168 x 53', 'ctPut p a 168 x 52'),
            ('cxExtent_data', 'store64 b x 33', 'store64 b x 34'),
            ('cxExtent_data', 'store32 b 1 49', 'store32 b 2 49'),
            ('cxExtent_scan', 'b = call ctPut p a 169 0 33', 'b = call ctPut p a 169 0 32'),
            ('cxGroup_scan', 'cursor = a + 0x4000', 'cursor = a + 0x3fff'),
            ('cxFree', 't = g + 0x3050', 't = g + 0x3048'),
        ])

    def test_cow_data_port(self):
        self._reject('CowPort', [
            ('cqOverlap', 'if b < f goto bad', 'if b < f goto good',
             'lt c e (lt b f no yes) yes', 'lt c e (lt b f yes yes) yes'),
            ('cqRun', 'if size > 0x3c0000', 'if size > 0x3c1000'),
            ('cqRun', 'if base != 0 goto bad', 'if base != 1 goto bad'),
            ('cqRun', 'if top > 0x1500000', 'if top >= 0x1500000'),
            ('cqData', 'if a >= f', 'if a > f'),
            ('cqData', 'if a >= e', 'if a > e'),
        ])

    def test_cow_header_geometry(self):
        self._reject('CowHeader', [
            ('csGeometry', 'if x > 0x3ec000', 'if x > 0x3ed000'),
            ('csGeometry', 'x = x & 4095', 'x = x & 2047'),
            ('csSuper', 'ctCrc s 4096', 'ctCrc s 4095'),
            ('csDevice', 'if x != 0x5800000', 'if x != 0x5801000'),
            ('csGeometry', 'if x < 163840', 'if x < 163841'),
        ])

    def test_cow_graph_bounds(self):
        self._reject('CowGraph', [
            ('ccReloc', 'if x != 0x2e2e0002', 'if x != 0x2e2e0001'),
            ('ccLedger', 'if 651 < n', 'if 652 < n'),
            ('ccLedger', 'if off < h', 'if off <= h'),
        ])

    def test_cow_inline_validation(self):
        self._reject('CowInline', [
            ('ciExtent', 'addr & 4095', 'addr & 2047'),
            ('ciExtent', 'if x < addr', 'if x <= addr'),
            ('ciFile_shape', 'if size == 0 goto done', 'if size == 1 goto done'),
            ('ciFile_shape', 'if 3932160 < size', 'if 3932161 < size'),
            ('ciWholeChecked', 'x = load64 q 37\nif x != 0', 'x = load64 q 37\nif x != 1',
             'eq offset (lit 0x0) next deny', 'eq offset (lit 0x1) next deny'),
            ('ciRoomChecked', 'return 2048', 'return 2047',
             'lt room width (ret (lit cawStride))',
             'lt room width (ret (lit cawBudget))'),
            ('ciLedgerChecked', 'x = n + n', 'x = n + pairs',
             'eq (plus rows rows) pairs publish deny',
             'eq (plus rows pairs) pairs publish deny'),
            ('ciRef', 'if j >= n', 'if j > n'),
            ('ciRef', 'x = len + 10', 'x = len + 11'),
            ('ciRef', 'ctItem p j id 12 parent n', 'ctItem p j id 13 parent n'),
            ('ciFile', 'ctItem p j id 1 0 160', 'ctItem p j id 2 0 160'),
            ('ciFile', 'if size == 0 goto bad', 'if size != 0 goto bad'),
            ('ciTarget_scan', 'x = load8 text 0', 'x = load8 text 1'),
            ('ciSize_scan', 'if x != sum', 'if x == sum'),
            ('ciPath_scan', 'if left == 0 goto bad', 'if left == 1 goto bad'),
            ('ciName', 'if 255 < n', 'if 256 < n'),
            ('ciPath', 'room = 2047', 'room = 255'),
            ('ciPath_scan', 'if room == 2048', 'if room == 256'),
            ('ciPath_scan', 'n = 2047 - room', 'n = 2048 - room'),
            ('ciPaths', 'dst = b + 0x4800', 'dst = b + 0x4100'),
            ('ciPaths_scan', 'dst = dst + 2048', 'dst = dst + 256'),
            ('ciRead_scan', 'if n == 32 goto bad', 'if n == 33 goto bad'),
            ('ciRead_scan', 'if n == 32 goto bad', 'if n == 16 goto bad'),
            ('ciName', 'if x == 0x2e2e', 'if x != 0x2e2e'),
            ('ciName_scan', 'if x == 47', 'if x == 48'),
            ('ciFile', 'if 0x81ff < mode', 'if 0x8200 < mode'),
            ('ciRead', 'if 170 < total', 'if 82 < total'),
        ])

    def test_cow_inline_emission(self):
        self._reject('CowEmit', [
            ('coBody', 'store64 q 0 37', 'store64 q 1 37'),
            ('coBody', 'len = size + 4095', 'len = size + 4094'),
            ('coBody', 'if size == 0 goto done', 'if size == 1 goto done'),
            ('CoOversizeChecked', 'if 3932160 < n', 'if 3932161 < n',
             'lt (lit cawLimit) size deny inspect', 'lt (lit 0x3c0001) size deny inspect'),
            ('CoForeignChecked', 'if owner != parent goto payload', 'if owner == parent goto payload',
             'eq owner parent (resume (plus total len)) (resume total)',
             'eq owner parent (resume total) (resume (plus total len))'),
            ('coBuild', 'start = g + 0x43800', 'start = g + 0x43000'),
            ('coBuild', 'if 32 < count', 'if 33 < count'),
            ('coBuild', 'coMeasure start stop 256', 'coMeasure start stop 257'),
            ('coBuild_indexes', 'coHashes p start stop next id 84', 'coHashes p start stop next id 96'),
            ('coBuild_scan', 'if ok == 2 goto directory', 'if ok == 1 goto directory'),
            ('coBuild_scan', 'coMeasure start stop id', 'coMeasure start stop 256'),
            ('coMeasure_scan', 'if 255 < n', 'if 256 < n'),
            ('coPick_scan', 'if h < limit', 'if h <= limit'),
            ('coHashes_scan', 'floor = h + 1', 'floor = h + 0'),
            ('coInode', 'store64 q size 16', 'store64 q size 24'),
            ('coBody', 'ctPut p id 12 x len', 'ctPut p id 13 x len'),
            ('coMeasure_scan', 'if 2048 < n', 'if 2049 < n'),
            ('coPick_scan', 'h = call coKey r kind\nif h < floor',
             'h = call coKey r kind\nif h <= floor'),
            ('coXPick_scan', 'h = call ciHash name n\nif h < floor',
             'h = call ciHash name n\nif h <= floor'),
        ])

    def test_cow_layout_helpers(self):
        self._reject('CowItems', [('ctCrc', 'if n < 32', 'if n < 31')])
        self._reject('CowPlace', [('caRank_scan', 'if b < a', 'if b <= a')])
        self._reject('CowRoots', [('crKey', 'if p < x goto bad', 'if p <= x goto bad')])

    def test_cow_sector_reads(self):
        self._reject('CowLoad', [
            ('ciUser', 'if n < 6 goto bad', 'if n < 5 goto bad'),
            ('ciUser', '0x72657375', '0x72657376'),
            ('ciAttr', 'if 170 < n goto bad', 'if 171 < n goto bad'),
            ('ciAttr', 'if j >= n goto bad', 'if j > n goto bad'),
            ('ciAttr', 'if len < 36', 'if len < 35'),
            ('ciAttr', 'if 4381 < len', 'if 4382 < len'),
            ('ciAttr', 'ctItem p j id 24 off', 'ctItem p j id 25 off'),
            ('ciAttr', 'ctZero q 17', 'ctZero q 16'),
            ('ciAttr', 'if n < x goto bad', 'if n <= x goto bad'),
            ('ciAttr', 'if 4096 < size goto bad', 'if 4097 < size goto bad'),
            ('ciAttr', 'if x != len goto bad', 'if x == len goto bad'),
            ('ciAttr', 'call ciUser name n', 'call ciUser name size'),
            ('ciAttr', 'if x != off goto bad', 'if x == off goto bad'),
            ('ciAttrs', 'if 170 < total', 'if 171 < total'),
            ('ciAttrs_scan', 'if x != 24 goto done', 'if x == 24 goto done'),
            ('ciAttrs_scan', 'if x == 0xa1ff', 'if x != 0xa1ff'),
            ('ciAttrs_scan', 'if count >= 8', 'if count > 8'),
            ('ciAttrs_scan', 'loc = row << 32', 'loc = row << 31'),
            ('ciAttrs_scan', 'store64 slot loc 16', 'store64 slot loc 8'),
            ('ciAttrs_scan', 'store64 b count 8', 'store64 b count 16'),
            ('vxPut', 'store8 endptr 0', 'store8 endptr 1'),
            ('vxPut', 'xaInstall node n src size 1', 'xaInstall node n src size 0'),
            ('vxOne', 'if ord > rows', 'if ord >= rows'),
            ('vxOne', 'if j >= 170', 'if j > 170'),
            ('vxOne', 'index = index - 1', 'index = index - 2'),
            ('vxOne', 'if ok != node goto bad', 'if ok == node goto bad'),
            ('vxOne', 'if mode != ok goto bad', 'if mode == ok goto bad'),
            ('vxOne', 'path = path + ok', 'path = path + 8'),
            ('vxOne', 'n = n - ok', 'n = n - 9'),
            ('vxOne', 'ctEqual path rel n', 'ctEqual path rel j'),
            ('vxRestore', 'if rows > 32', 'if rows > 33'),
            ('vxRestore', 'if n > 8 goto bad', 'if n > 9 goto bad'),
            ('vxRestore', 'cursor = b + 16', 'cursor = b + 8'),
            ('vxRestore_again', 'cursor = cursor + 8', 'cursor = cursor + 4'),
            ('cbOpen', 'kAlloc 0x880000', 'kAlloc 0x87f000'),
            ('cbOpen', 'other = g + 0x440000', 'other = g + 0x43f000'),
            ('cbFetch_leaf', 'a = load64 row 8200', 'a = load64 row 8216'),
            ('cdSectors', 'if n > 0x3c0000', 'if n > 0x3c1000'),
            ('cdIO', 'a = a >> 12', 'a = a >> 9'),
            ('cdIO_page', 'cpPage q p a kind', 'cpPage q p a 8'),
            ('cdSectors_page', 'vdCrc p 4096', 'vdCrc p 4095'),
            ('cdSectors_page', 'sums = sums + 4', 'sums = sums + 8'),
            ('cdMismatchChecked', 'if x != crc goto bad', 'if x == crc goto bad',
             ':= eq expected actual advance refuse', ':= eq expected actual refuse advance'),
            ('cdCheck', 'if left > 32', 'if left > 33'),
            ('cdCheck', 'cdSectors g 0', 'cdSectors g 1'),
            ('cdCheck_file', 'tail = tail + n', 'tail = tail + span'),
            ('cbFetch_leaf', 'cdIO q g 8', 'cdIO q g 9'),
            ('cbFetch_leaf', 'ok = call cdCheck g\nreturn ok', 'ok = call cdCheck g\nreturn 1'),
        ])

    def test_cow_sector_publication(self):
        self._reject('CowCommit', [
            ('cvStage', 'ccRuns g spare next', 'ccRuns g g next'),
            # The last copy borrows x, but p must still address the backup.
            ('cvStage', 'call kCopy t x 65536', 'call kCopy t p 65536'),
            ('cvStage', 'cdCheck spare', 'cdCheck g'),
            ('cvStage', 'call csSuper p 0x4000000', 'call csSuper spare 0x4000000'),
            ('cvAux', 'x = bytes >> 10', 'x = bytes >> 12'),
            ('cvAux', 'cdSectors g 1', 'cdSectors g 0'),
            ('cvBody', 'cdIO q spare 9', 'cdIO q g 9'),
            ('cvBeforeLeafChecked', 'cdIO q spare 9\nif ok != 1', 'cdIO q spare 9\nif ok == 1',
             'eq ok (lit 0x1) first stop', 'eq ok (lit 0x1) stop first'),
            ('cvBody_leaf', 'addr = load64 row 8216', 'addr = load64 row 8200'),
            ('cvPublish', 'store64 q 1 40', 'store64 q 0 40'),
            ('cvCommit', 'x = load64 q 40\nif x != 0 goto bad\nx = load64 q 104',
             'x = load64 q 104\nif x != 0 goto bad\nx = load64 q 104'),
        ])

    def test_cow_sector_runs(self):
        self._reject('CowGraph', [
            ('ccAddress', 'a = 0x1140000', 'a = 0xd00000'),
            ('ccAddress', 'if base >= 0x10c0000', 'if base >= 0xd00000'),
            ('ccAddress', 'a = load64 g 9224', 'a = load64 g 9216'),
            ('ccFreshChecked', 'if a >= 0x1140000 goto save', 'if a < 0x1140000 goto save',
             'lt edge high (save high) (save edge)', 'lt edge high (save edge) (save high)'),
            ('ccAdjacentChecked', 'if base != a goto bad', 'if base == a goto bad',
             ':= eq seen required advance deny', ':= eq seen required deny advance'),
            ('ccFileChecked', 'if size > 3932160', 'if size > 3932161',
             'lt (lit cawLimit) size deny proceed', 'lt (lit 0x3c0001) size deny proceed'),
            ('ccRoomChecked', 'room = 0x3c0000 - used', 'room = 0x3c0001 - used',
             'lt (sat (lit cawLimit) used) span deny proceed',
             'lt (sat (lit 0x3c0001) used) span deny proceed'),
            ('ccPiece', 'if n >= 32', 'if n >= 33'),
            ('ccRuns', 'if left > 32', 'if left > 33'),
            ('ccRuns', 'b = g + 0x43800', 'b = g + 0x43000'),
            ('ccPiece', 'gen = span - size', 'gen = span - span'),
            ('ccPiece', 'store64 p ino 16', 'store64 p addr 16'),
            ('ccPiece', 'store64 p gen 24', 'store64 p next 24'),
            ('ccRuns_scan', 'b = len + 163840', 'b = 163840'),
            ('ccGraph', 'ccRuns g g 0', 'ccRuns g g 1'),
        ])

    def test_cow_auxiliary_slots(self):
        self._reject('CowPlace', [
            ('caMore', 'n = n | m', 'n = n & m'),
            ('caNext', 'if n == 0 goto finish', 'if n != 0 goto finish'),
            ('caNext', 'if i == 5 goto block', 'if i == 6 goto block'),
        ])
        self._reject('CowRoots', [
            ('crChange', 'crEdit g next 7 7 8512', 'crEdit g next 7 7 8640'),
            ('crChange', 'crEdit g next 10 11 8640', 'crEdit g next 10 11 8512'),
        ])
        self._reject('CowGeometry', [
            ('ckSums', 'n = bytes >> 10', 'n = bytes >> 12'),
            ('ckSums', '0xfffffffffffffff6 128 a n', '0xfffffffffffffff6 128 0 n'),
            ('ckAux', 'ckGroup p 0 0xd00000 0x800000 u 1', 'ckGroup p 0 0xd00000 0x800000 0 1'),
            ('ckAux', 'ckSums g u', 'ckSums g 0'),
        ])
