"""Offline extent metadata tests. No image or file payload required."""
from struct import pack, pack_into
import unittest

if __package__:
    from . import cow_sectors as cow
else:
    import cow_sectors as cow


CAP = 960 * 4096


def decode(*sizes, mode=0x81a4, base=cow.BASE, offset=0):
    items = {}
    for ino, size in enumerate((0, *sizes), 256):
        inline = size <= 2048
        length = size if inline else ((size + 4095) // 4096) * 4096
        inode = bytearray(160)
        pack_into('<QQ', inode, 16, size, length)
        pack_into('<I', inode, 52, 0x41ed if ino == 256 else mode)
        items[ino, 1, 0] = bytes(inode)
        if size:
            header = pack('<QQIB', 1, length, 0, not inline)
            body = b'x' * size if inline else pack('<4Q', base, length, offset, length)
            items[ino, 108, 0] = header + body
            if not inline:
                base += length
    return cow._files(items, 1)


class LargeSectors(unittest.TestCase):
    def test_file_limit(self):
        for size, length in [(131073, 135168), (2097152, 2097152), (2097153, 2101248),
                             (CAP - 1, CAP), (CAP, CAP)]:
            self.assertEqual(decode(size), ((cow.BASE, length, 257, size),))
        with self.assertRaisesRegex(ValueError, 'regular file mode or length'):
            decode(CAP + 1)

    def test_rounded_budget(self):
        self.assertEqual(decode(2049, CAP - 4097), (
            (cow.BASE, 4096, 257, 2049),
            (cow.BASE + 4096, CAP - 4096, 258, CAP - 4097)))
        with self.assertRaisesRegex(ValueError, 'allocation limit'):
            decode(2049, CAP - 2049)

    def test_inline_and_records(self):
        self.assertEqual(decode(2048, mode=0xa1ff), ())
        with self.assertRaisesRegex(ValueError, 'symlink length'):
            decode(2049, mode=0xa1ff)
        for count in (16, 17, 32):
            with self.subTest(count=count):
                self.assertEqual(decode(*([1] * (count - 1)), 2048), ())
        with self.assertRaisesRegex(ValueError, 'excess names'):
            decode(*([1] * 33))

    def test_alignment(self):
        self.assertEqual(decode(CAP, base=cow.END - CAP)[0][0], cow.END - CAP)
        with self.assertRaisesRegex(ValueError, 'unaligned'):
            decode(CAP, base=cow.BASE + 1)
        with self.assertRaisesRegex(ValueError, 'partial'):
            decode(CAP, offset=4096)

    def test_displaced_extent(self):
        low = decode(CAP)
        high = decode(CAP, base=cow.END - CAP)
        self.assertEqual(cow._placement((), low), (cow.BASE, CAP))
        self.assertEqual(cow._placement(low, high), (cow.END - CAP, CAP))
        self.assertEqual(cow._placement(high, low), (cow.BASE, CAP))
        # A foreign run need not sit in either canonical window.
        old = decode(4096, CAP - 4096, base=cow.BASE + (1 << 20))
        edge = old[-1][0] + old[-1][1]
        fresh = decode(cow.END - edge, base=edge)
        self.assertEqual(cow._placement(old, fresh), (edge, cow.END - edge))
        with self.assertRaisesRegex(ValueError, 'overlaps'):
            cow._placement(old, high)
        with self.assertRaisesRegex(ValueError, 'wrong fresh'):
            cow._placement(old, decode(4096, base=edge + 4096))


if __name__ == '__main__':
    unittest.main()
