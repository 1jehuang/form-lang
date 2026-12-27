"""Independent inventory and packed leaf limits, entirely in memory."""
from struct import pack_into
import unittest

if __package__:
    from . import cow_linux, cow_sectors
else:
    import cow_linux, cow_sectors


def _leaf(files, indexes):
    # Index payloads are opaque to the run oracle.
    items = {(256, 96, i + 2): b'x' for i in range(indexes)}
    for i in range(files + 1):
        inode = bytearray(160)
        pack_into('<I', inode, 52, 0o100644 if i else 0o40755)
        items[256 + i, 1, 0] = inode
    block = bytearray(cow_sectors.LEAF)
    pack_into('<I', block, 96, len(items))
    end = len(block)
    for i, (key, value) in enumerate(sorted(items.items())):
        end -= len(value)
        block[end:end + len(value)] = value
        pack_into('<QBQII', block, 101 + 25 * i, *key, end - 101, len(value))
    return block


class CountTests(unittest.TestCase):
    def test_boundaries(self):
        for n in (16, 17, 32):
            files = {f'f{i}': b'' for i in range(n)}
            self.assertEqual(len(cow_linux._expected(files)), 2 * n)
            self.assertEqual(cow_sectors._files(cow_sectors._items(_leaf(n, n)), 1), ())
        with self.assertRaisesRegex(ValueError, 'test files'):
            cow_linux._expected({f'f{i}': b'' for i in range(33)})

    def test_independent_caps(self):
        for counts in ((33, 32), (32, 33)):
            items = cow_sectors._items(_leaf(*counts))
            with self.assertRaisesRegex(ValueError, 'excess names'):
                cow_sectors._files(items, 1)

    def test_inventory_constraints(self):
        cow_linux._expected({'a' * 64: b'x' * 2048})
        for files in ({}, {'A': b''}, {'a/b': b''}, {'a' * 65: b''}, {'a': b'x' * 2049}):
            with self.assertRaises(ValueError):
                cow_linux._expected(files)

    def test_leaf_structure(self):
        block = _leaf(32, 32)
        block[101 + 17] ^= 1  # Break the first packed span.
        with self.assertRaisesRegex(ValueError, 'packed item span'):
            cow_sectors._items(block)
        pack_into('<I', block, 96, cow_sectors.LEAF // 25 + 1)
        with self.assertRaisesRegex(ValueError, 'oversized leaf'):
            cow_sectors._items(block)
