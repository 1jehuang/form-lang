"""Inert byte-item controls. No volume, paths, or external tools required."""
from struct import pack, pack_into
import unittest

if __package__:
    from . import cow_sectors as cow
else:
    import cow_sectors as cow


def inode(mode, size, used):
    return pack('<16xQQ20xI104x', size, used, mode)


def regular(base, length):
    return pack('<QQIB4Q', 9, length, 0, 1, base, length, 0, length)


class SectorTests(unittest.TestCase):
    def setUp(self):
        self.items = {(256, 1, 0): inode(0o40755, 8, 0),
                      (257, 1, 0): inode(0o100644, 2049, 4096),
                      (257, 108, 0): regular(cow.BASE, 4096)}

    def test_boundaries(self):
        self.items[258, 1, 0] = inode(0o100644, 131072, 131072)
        self.items[258, 108, 0] = regular(cow.BASE+4096, 131072)
        self.assertEqual(cow._files(self.items, 9), ((cow.BASE, 4096, 257, 2049),
                                                    (cow.BASE+4096, 131072, 258, 131072)))
        for addr in (cow.BASE, cow.BASE+8192, cow.END-4096, cow.BASE+4097):
            self.items[258, 108, 0] = regular(addr, 131072)
            with self.assertRaisesRegex(ValueError, 'noncontiguous|out-of-group'):
                cow._files(self.items, 9)

    def test_inline(self):
        self.items[257, 1, 0] = inode(0o120777, 2048, 2048)
        self.items[257, 108, 0] = pack('<QQ5x', 9, 2048) + b'x'*2048
        self.assertEqual(cow._files(self.items, 9), ())
        self.items[257, 1, 0] = inode(0o120777, 2049, 4096)
        with self.assertRaisesRegex(ValueError, 'symlink length'):
            cow._files(self.items, 9)

    def test_extent_fields(self):
        raw = self.items[257, 108, 0]
        for pos in (0, 8, 16, 17, 18, 19, 20, 21, 29, 37, 45):
            with self.subTest(pos=pos), self.assertRaises(ValueError):
                item = bytearray(raw)
                item[pos] ^= 1
                cow._files({**self.items, (257, 108, 0): bytes(item)}, 9)
        with self.assertRaisesRegex(ValueError, 'extra file extent'):
            cow._files({**self.items, (257, 108, 1): raw}, 9)
        self.items[257, 1, 0] = inode(0o100644, 2049, 2049)
        with self.assertRaisesRegex(ValueError, 'allocated bytes'):
            cow._files(self.items, 9)

    def test_crc_and_repinned_padding(self):
        run = ((0, 4096, 257, 2049),)
        key = ((1 << 64)-10, 128, 0)
        good = bytes(4096)
        sums = {key: pack('<I', cow.media.crc32c(good))}
        cow._checksums(good, run, sums)
        with self.assertRaisesRegex(ValueError, 'CRC mismatch'):
            cow._checksums(b'x'+good[1:], run, sums)
        bad = good[:-1]+b'x'
        with self.assertRaisesRegex(ValueError, 'EOF padding'):
            cow._checksums(bad, run, {key: pack('<I', cow.media.crc32c(bad))})
        with self.assertRaisesRegex(ValueError, 'coverage'):
            cow._checksums(good, run, {key: sums[key]*2})

    def test_hostile_lengths(self):
        for image in (None, b'', bytes(4096)):
            with self.assertRaisesRegex(ValueError, 'designated'):
                cow.sectors(image)
        block = bytearray(cow.LEAF)
        pack_into('<I', block, 96, 1)
        pack_into('<QBQII', block, 101, 257, 108, 0, 0xffffffff, 53)
        with self.assertRaisesRegex(ValueError, 'packed item span'):
            cow._items(block)


if __name__ == '__main__':
    unittest.main()
