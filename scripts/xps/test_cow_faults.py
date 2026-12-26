"""Sparse inert fixture: only the fields required by the graph-cut contract."""
import unittest
from struct import pack_into

if __package__:
    from .cow_faults import CASES, fault
    from .persist_format import crc32c
else:
    from cow_faults import CASES, fault
    from persist_format import crc32c


def seal(buf, pos, size=16384):
    pack_into('<I', buf, pos, crc32c(buf[pos + 32:pos + size]))


def fixture():
    buf = bytearray(134217728)
    pack_into('<8s4Q', buf, 0, b'BTRCOW01', len(buf), 4096, 16384, 1)
    for pos in (65536, 67108864):
        pack_into('<Q8x8s3Q', buf, pos + 48, pos, b'_BHRfS_M', 10, 30474240, 22036480)
        pack_into('<Q24xII', buf, pos + 112, len(buf), 4096, 16384)
        seal(buf, pos, 4096)

    def item(slot, obj, kind, key, start, size):
        pack_into('<QBQII', buf, pos + 101 + slot * 25, obj, kind, key, start - 101, size)
        return pos + start

    for pos, copy, owner, count in ((22036480, 30425088, 3, 4),
                                    (38862848, 72417280, 1, 12),
                                    (38961152, 72515584, 2, 10),
                                    (38977536, 72531968, 5, 16),
                                    (38993920, 72548352, 10, 10)):
        logical = pos if owner == 3 else pos - 8388608
        pack_into('<Q24xQQI', buf, pos + 48, logical, 9 if owner == 3 else 10, owner, count)
        if owner == 3:
            for slot, key, start, length, flags, base in (
                    (2, 22020096, 16094, 8388608, 34, 22020096),
                    (3, 30408704, 15982, 33554432, 36, 38797312)):
                p = item(slot, 256, 228, key, start, 112)
                pack_into('<4Q12xHHQQ16xQQ', buf, p, length, 2, 65536, flags,
                          2, 1, 1, base, 1, base + length)
        elif owner == 1:
            for slot, tree, start, addr in ((0, 2, 15945, 30572544), (3, 5, 15050, 30588928),
                                            (9, 10, 13524, 30605312)):
                pack_into('<Q', buf, item(slot, tree, 132, 0, start, 439) + 176, addr)
        elif owner == 2:
            pack_into('<3QBQ', buf, item(8, 30588928, 169, 0, 16087, 33), 1, 10, 2, 176, 5)
        elif owner == 5:
            pack_into('<QB18xHB6s', buf, item(3, 256, 84, 1995961810, 16140, 36),
                      257, 1, 6, 1, b'marker')
            pack_into('<16xQQ', buf, item(8, 257, 1, 0, 15838, 160), 13, 13)
            pack_into('<8xQ5x13s', buf, item(10, 257, 108, 0, 15788, 34), 13, b'hello linux!\n')
        else:
            pack_into('<I', buf, item(5, 30408704, 198, 33554432, 16360, 8), 4)
        seal(buf, pos)
        buf[copy:copy + 16384] = buf[pos:pos + 16384]
    return bytes(buf)


def check_cuts(test, image):
    expected = bytearray(image)
    fs = (38977536, 72531968)
    cases = {
        'stripe': (fs[:1], 15809, 'B', 72),
        'inode': (fs, 15854, 'Q', 14),
        'separator': (fs, 185, 'Q', 1995961811),
        'extent': ((38961152, 72515584), 16112, 'Q', 4),
        'free': ((38993920, 72548352), 16360, 'I', 5),
        'geometry': ((22036480, 30425088), 16038, 'Q', 134217728),
    }
    test.assertEqual(CASES, tuple(cases))
    for name, (positions, offset, fmt, value) in cases.items():
        for pos in positions:
            pack_into('<' + fmt, expected, pos + offset, value)
            seal(expected, pos)
            test.assertNotEqual(expected[pos:pos + 4], image[pos:pos + 4])
        result = fault(image, name)
        test.assertTrue(result == expected, name)
        with test.assertRaises(ValueError):
            fault(result, name)
        del result
        for pos in positions:
            expected[pos:pos + 16384] = image[pos:pos + 16384]


class GraphCuts(unittest.TestCase):
    def test_exact_images(self):
        check_cuts(self, fixture())

    def test_rejections(self):
        buf = bytearray(fixture())
        with self.assertRaises(ValueError):
            fault(bytes(buf), 'other')
        with self.assertRaises(ValueError):
            fault(b'', 'inode')
        for offset in (0, 65536, 72531968):
            buf[offset] ^= 1
            with self.assertRaises(ValueError):
                fault(bytes(buf), 'inode')
            buf[offset] ^= 1
        for pos in (38977536, 72531968):
            buf[pos + 301] ^= 1  # inode object id, both mirrors resealed
            seal(buf, pos)
        with self.assertRaises(ValueError):
            fault(bytes(buf), 'inode')


if __name__ == '__main__':
    unittest.main()
