"""Run with TMPDIR pointing at a private scratch directory."""
from dataclasses import replace
import subprocess
import tempfile
import unittest
from pathlib import Path

if __package__:
    from .btrfs_fixture import _crc, _metadata, damage_sibling, locate, repair_leaf, repair_sector
else:
    from btrfs_fixture import _crc, _metadata, damage_sibling, locate, repair_leaf, repair_sector


def fixture(profile="single", siblings=False):
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        root = base / 'root'
        (root / '@').mkdir(parents=True)
        (root / '@' / 'initrd').write_bytes(bytes(range(250)) * 1600)
        (root / 'initrd').write_bytes(b'decoy')
        subvols = "--subvol default:@"
        if siblings:
            (root / "@home").mkdir()
            (root / "@log").mkdir()
            subvols = "--subvol @ --subvol @home --subvol @log"
        image = base / 'image.btrfs'
        with image.open('xb') as out:
            out.truncate(256 << 20)
        subprocess.run(f'mkfs.btrfs -q -K -n 16384 -s 4096 -m {profile} -d single '
                       f'--csum crc32c --rootdir root {subvols} '
                       '--compress zstd:3 image.btrfs'.split(), cwd=base, check=True)
        return image.read_bytes()


class FixtureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.image = fixture()
        cls.loc = locate(cls.image)

    def test_offsets(self):
        b, loc = self.image, self.loc
        self.assertEqual((loc.chunk_mirror, loc.default_mirror, loc.checksum_mirror), (0, 0, 0))
        self.assertEqual(loc.root, 256)
        self.assertEqual(b[loc.default_id:loc.default_id+8], (256).to_bytes(8, 'little'))
        self.assertEqual(b[loc.default_id+30:loc.default_id+37], b'default')
        self.assertTrue(101 <= loc.default_id-loc.default_leaf <= 16384-37)
        self.assertEqual(b[loc.frame:loc.frame+4], bytes.fromhex('28b52ffd'))
        self.assertEqual(loc.length, 4096)
        self.assertEqual(loc.checksum, loc.last_checksum)
        self.assertIn(bytes(range(128)), b[loc.frame:loc.frame+loc.length])

    def test_wrong_default(self):
        b, loc = bytearray(self.image), self.loc
        b[loc.default_id:loc.default_id+8] = (5).to_bytes(8, 'little')
        repair_leaf(b, loc.default_leaf)
        if loc.default_mirror:
            b[loc.default_mirror:loc.default_mirror+16384] = b[loc.default_leaf:loc.default_leaf+16384]
        with self.assertRaisesRegex(ValueError, 'wrong default'):
            locate(b)

    def test_changed_sector(self):
        b = bytearray(self.image)
        b[self.loc.frame+64] ^= 1
        with self.assertRaisesRegex(ValueError, 'data CRC'):
            locate(b)

    def test_sector_selection(self):
        # Synthetic extent spanning three adjacent genuine checksummed sectors.
        # Only locator semantics are tested, not filesystem validity.
        image = bytearray(self.image)
        for off, p in self.extents(image):
            image[p+29:p+37] = (12288).to_bytes(8, "little")
            repair_leaf(image, off)
        loc = locate(image)
        self.assertGreater(loc.length, 4096)
        self.assertNotEqual(loc.checksum, loc.last_checksum)
        leaf = loc.checksum_leaf
        self.assertEqual(int.from_bytes(image[leaf+88:leaf+96], 'little'), 7)
        for last, pos, dest in ((False, loc.frame, loc.checksum),
                                (True, loc.frame+loc.length-4096, loc.last_checksum)):
            self.assertTrue(leaf+101 <= dest <= leaf+16384-4)
            b = bytearray(image)
            b[pos+4095] ^= 1
            with self.assertRaisesRegex(ValueError, 'data CRC'):
                repair_sector(b, loc, not last)
            expected = bytearray(image)
            expected[pos+4095] ^= 1
            self.assertEqual(b, expected)
            expected[dest:dest+4] = _crc(expected[pos:pos+4096])
            repair_leaf(expected, leaf)
            if loc.checksum_mirror:
                mirror = loc.checksum_mirror
                expected[mirror:mirror+16384] = expected[leaf:leaf+16384]
            repair_sector(b, loc, last)
            self.assertEqual(b, expected)
            self.assertEqual(locate(b), loc)
            del b, expected

    def test_bad_location(self):
        loc = self.loc
        b = bytearray(self.image)
        for bad in (replace(loc, frame=-4096), replace(loc, length=0),
                    replace(loc, checksum=loc.checksum+4),
                    replace(loc, checksum_leaf=loc.default_leaf),
                    replace(loc, last_checksum=len(b))):
            with self.assertRaises(ValueError):
                repair_sector(b, bad)
        self.assertEqual(b, self.image)

    def test_features(self):
        s = 65536
        for bit in (2, 16):
            b = bytearray(self.image)
            b[s+188] ^= bit
            b[s:s+4] = _crc(b[s+32:s+4096])
            with self.assertRaisesRegex(ValueError, 'features'):
                locate(b)

    def extents(self, b):
        # Independent physical scan for the selected filesystem's extent records.
        for off in range(0, len(b), 16384):
            if b[off+88:off+96] != self.loc.root.to_bytes(8, 'little'):
                continue
            if b[off+32:off+48] != b[65568:65584] or b[off+100]:
                continue
            for i in range(int.from_bytes(b[off+96:off+100], 'little')):
                key = off+101+25*i
                if b[key+8] == 108 and not any(b[key+9:key+17]):
                    p = off+101+int.from_bytes(b[key+17:key+21], 'little')
                    if b[p+16] == 3:
                        yield off, p

    def test_missing_compression(self):
        b = bytearray(self.image)
        changed = 0
        for off, p in self.extents(b):
            b[p+16] = 0
            repair_leaf(b, off)
            changed += 1
        self.assertGreater(changed, 0)
        with self.assertRaisesRegex(ValueError, 'regular Zstd'):
            locate(b)


class DupTest(FixtureTest):
    @classmethod
    def setUpClass(cls):
        cls.image = fixture('dup')
        cls.loc = locate(cls.image)

    def test_offsets(self):
        b, loc = bytearray(self.image), self.loc
        for first, second in ((loc.chunk_leaf, loc.chunk_mirror),
                              (loc.default_leaf, loc.default_mirror),
                              (loc.checksum_leaf, loc.checksum_mirror)):
            self.assertGreater(min(first, second), 0)
            self.assertGreaterEqual(abs(first-second), 16384)
            self.assertEqual(b[first:first+16384], b[second:second+16384])
            for off in (first, second):
                with self.subTest(off=off):
                    b[off+72] ^= 1
                    with self.assertRaisesRegex(ValueError, 'metadata CRC'):
                        locate(b)
                    repair_leaf(b, off)
                    with self.assertRaisesRegex(ValueError, 'divergent metadata'):
                        locate(b)
                    b[off:off+16384] = bytes(16384)
                    with self.assertRaisesRegex(ValueError, 'metadata CRC'):
                        locate(b)
                    b[off:off+16384] = self.image[off:off+16384]

    def test_stripes(self):
        b = bytearray(self.image)
        s = 65536
        p = s+811+17
        for rel, data, reason in ((44, b'', 'stripe profile'),
                                  (80, b'', 'foreign stripe'),
                                  (96, bytes([b[p+96] ^ 1]), 'foreign stripe'),
                                  (88, b[p+56:p+64], 'stripe overlap'),
                                  (88, len(b).to_bytes(8, 'little'), 'stripe bounds')):
            with self.subTest(reason=reason, rel=rel):
                b[p+rel:p+rel+len(data)] = data
                b[s:s+4] = _crc(b[s+32:s+4096])
                with self.assertRaisesRegex(ValueError, reason):
                    locate(b)
                b[s:s+4096] = self.image[s:s+4096]


class SiblingTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.image = fixture('dup', siblings=True)
        _, roots, tree, cls.copies, _ = _metadata(cls.image, siblings=True)
        cls.children = {cls.image[p+18:p+n]: (k, int.from_bytes(cls.image[p+8:p+16], 'little'))
                        for a, t, k, p, n in roots if (a, t) == (5, 156)}
        cls.records = {(a, t, k): p for a, t, k, p, _ in roots + tree(5)}

    def refused(self, b, kind='name'):
        before = bytes(b)
        with self.assertRaises(ValueError):
            damage_sibling(b, kind)
        self.assertEqual(b, before)

    def test_exact_damage(self):
        child, seq = self.children[b'@']
        for kind, owner, key, rel in (
                ('back', 1, (child, 144, 5), 8), ('name', 5, (256, 84, 512897553), 30),
                ('index', 5, (256, 96, seq), 0), ('sibling', 1, (5, 156, self.children[b'@log'][0]), 8)):
            with self.subTest(kind=kind):
                b = bytearray(self.image)
                damage_sibling(b, kind)
                self.refused(b, 'back')
                first, second = self.copies[owner]
                self.assertEqual(b[first:first+16384], b[second:second+16384])
                for off in (first, second):
                    self.assertEqual(b[off:off+4], _crc(b[off+32:off+16384]))
                    b[off+self.records[key]-first+rel] ^= 1
                    repair_leaf(b, off)
                self.assertEqual(b, self.image)

    def test_invalid(self):
        self.refused(bytearray(self.image), 'unknown')
        first, second = self.copies[1]
        b = bytearray(self.image)
        b[second+80] ^= 1
        self.refused(b)
        repair_leaf(b, second)
        self.refused(b)
        for rel in (80, 101+17, 101+7):  # generation, item offset, key order
            b = bytearray(self.image)
            for off in (first, second):
                b[off+rel] ^= 1
                repair_leaf(b, off)
            self.refused(b)


if __name__ == '__main__':
    unittest.main()
