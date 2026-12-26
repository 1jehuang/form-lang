"""Small synthetic leaf, with the chunk/root traversal mocked out."""
import struct
import unittest
from unittest.mock import patch

if __package__:
    from . import punch_layout as layout
else:
    import punch_layout as layout


class Punch(unittest.TestCase):
    def setUp(self):
        self.buf = b = bytearray(98304)
        self.items = items = [(300, 1, 0, 18000, 160)]
        cursor = 32000

        def item(t, key, size):
            nonlocal cursor
            cursor -= size
            struct.pack_into('<QBQ', b, 16384+101+25*len(items), ino, t, key)
            items.append((ino, t, key, cursor, size))
            return cursor

        for index, (name, charge, sides) in enumerate([
                (b's-head', 6, [(2, 6)]), (b's-mid', 6, [(0, 2), (4, 4)]),
                (b's-end', 4, [(0, 4)]), (b's-all', 0, []),
                (b's-keep', 8, [(0, 1), (1, 2), (3, 5)])]):
            ino = 701 + index*7
            inode = item(1, 0, 160)
            struct.pack_into('<QQ', b, inode+16, 32768, charge*4096)
            struct.pack_into('<I', b, inode+52, 0o100644)
            ref = item(12, 256, 10+len(name))
            struct.pack_into('<H', b, ref+8, len(name))
            b[ref+10:ref+10+len(name)] = name
            for start, count in sides:
                p = item(108, start*4096, 53)
                if start == 1:
                    fields = (8192, 0, 2, 86016, 8192, 0, 8192)
                else:
                    disk = 65536 + index*4096
                    b[disk:disk+4] = bytes.fromhex('28b52ffd')
                    fields = (32768, 3, 1, disk, 4096, start*4096, count*4096)
                struct.pack_into('<QIBQQQQ', b, p+8, *fields)
        layout.fs.repair_leaf(b, 16384)
        b[32768:49152] = b[16384:32768]

        def metadata(blob, siblings):
            self.assertTrue(siblings)
            self.assertEqual(blob[16384:32768], blob[32768:49152])
            self.assertEqual(blob[16384:16388], layout.fs._crc(blob[16416:32768]))

            def u(p, size=8):
                return int.from_bytes(blob[p:p+size], 'little')

            def tree(owner, *, pages):
                self.assertEqual(owner, 256)
                for j, (_, _, _, p, _) in enumerate(items):
                    pages[p] = (16384, 32768, 16485+25*j)
                return [(i, t, u(16494+j*25) if t == 108 else k, p, n)
                        for j, (i, t, k, p, n) in enumerate(items)]

            return u, [], tree, {256: (16384, 32768)}, lambda addr, n, t: (addr,)

        mock = patch.object(layout.fs, '_metadata', metadata)
        mock.start()
        self.addCleanup(mock.stop)

    def test_controls(self):
        self.assertIsNone(layout.inspect(bytes(self.buf)))
        for kind in ('under', 'due', 'short', 'backing', 'overlap', 'data'):
            with self.subTest(kind=kind):
                buf = self.buf.copy()
                layout.damage(buf, kind)
                with self.assertRaises(ValueError):
                    layout.inspect(bytes(buf))
                before = buf.copy()
                with self.assertRaises(ValueError):
                    layout.damage(buf, 'due')
                self.assertEqual(buf, before)

    def test_unknown(self):
        before = self.buf.copy()
        with self.assertRaises(ValueError):
            layout.damage(self.buf, 'other')
        self.assertEqual(self.buf, before)


if __name__ == '__main__':
    unittest.main()
