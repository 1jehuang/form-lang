"""Synthetic inode and inline items only, no filesystem or guest required."""
from struct import pack_into
import unittest
from unittest.mock import patch

if __package__:
    from . import link_layout as layout
else:
    import link_layout as layout


class LinkDamage(unittest.TestCase):
    def test_post_write_identity(self):
        buf = bytearray(224)

        def read(offset, size):
            return int.from_bytes(buf[offset:offset+size], 'little')

        for count, uid, gid, mode in ((3, 1000, 100, 0o100660), (1, 70000, 80000, 0o100664),
                                      (1, 0, 81, 0o40775), (1, 1001, 1002, 0o120777)):
            pack_into('<IIII', buf, 64+40, count, uid, gid, mode)
            layout._identity(read, 64, count, mode, (uid, gid))
            with self.assertRaisesRegex(ValueError, 'link ownership'):
                layout._identity(read, 64, count, mode, (gid, uid))
            for pos in range(64+40, 64+56):
                buf[pos] ^= 1
                with self.subTest(pos=pos), self.assertRaises(ValueError):
                    layout._identity(read, 64, count, mode, (uid, gid))
                buf[pos] ^= 1

    def fixture(self, padded, flip=False):
        data = bytearray(32768)
        target = b'usr/lib' if padded else b'../base/' + bytes.fromhex('c3a9e282acf09f8cb1')
        payload = target + (b'\0' if padded != flip else b'')
        data[216] = len(target)
        data[224] = data[408] = len(payload)
        data[421:421+len(payload)] = payload
        return data, [(913, 108, 0, 400, 21+len(payload))]

    def test_conflation_and_lengths(self):
        for padded in (False, True):
            data, items = self.fixture(padded, flip=True)
            with self.assertRaisesRegex(ValueError, 'inline symlink'):
                layout._inline(data, items, 913, 200, padded=padded)
            data, items = self.fixture(padded)
            n = items[0][-1]
            for offset, length in [(1, n), (0, n-1), (0, n+1)]:
                with self.assertRaisesRegex(ValueError, 'inline symlink'):
                    layout._inline(data, [(913, 108, offset, 400, length)], 913, 200, padded=padded)
            for at in (216, 416, 420, 421):
                changed = data.copy()
                changed[at] ^= 1
                with self.assertRaisesRegex(ValueError, 'inline symlink'):
                    layout._inline(changed, items, 913, 200, padded=padded)

    def test_exact_payload_and_dup(self):
        compact = {'c1': (8, 'c29f'), 'overlong2': (8, 'c0af'),
                   'overlong3': (10, 'e09fbf'), 'overlong4': (13, 'f08fbfbf'),
                   'surrogate': (10, 'eda080'), 'range': (13, 'f4908080'),
                   'slash': (15, '2f'), 'truncated': (13, '78f09f8c'),
                   'embedded': (4, '00')}
        expected = set('under over reserved length index name type owner'.split())
        pages = {item: (0, 16384, None) for item in (200, 400)}
        for padded, prefix, edits, stored in [(False, 'compact', compact, 17),
                                              (True, 'padded', {'sentinel': (7, '78')}, 8)]:
            original, items = self.fixture(padded)
            targets = layout._inline(original, items, 913, 200, padded=padded)
            cases = {key: (400, 421+at, bytes.fromhex(value)) for key, (at, value) in edits.items()}
            cases[prefix+'_alloc_plus'] = (200, 224, (stored+1).to_bytes(8, 'little'))
            cases[prefix+'_alloc_minus'] = (200, 224, (stored-1).to_bytes(8, 'little'))
            cases[prefix+'_ram'] = (400, 408, (7 if padded else 18).to_bytes(8, 'little'))
            self.assertEqual(set(targets), set(cases))
            expected.update(cases)
            for key, (item, pos, value) in cases.items():
                with self.subTest(key=key):
                    self.assertEqual(layout.FAULTS[key], 'disk inode or data')
                    self.assertEqual(targets[key], (item, pos, len(value), int.from_bytes(value, 'little')))
                    self.assertGreaterEqual(pos, item)
                    self.assertLessEqual(pos+len(value), 360 if item == 200 else 421+stored)
                    data = original.copy()
                    with patch.object(layout, '_layout', return_value=(pages, targets)):
                        layout.damage(data, key)
                    leaf = original[:16384]
                    leaf[pos:pos+len(value)] = value
                    leaf[:4] = layout.fs._crc(leaf[32:])
                    self.assertEqual(data, leaf * 2)
                    with self.assertRaisesRegex(ValueError, 'inline symlink'):
                        layout._inline(data, items, 913, 200, padded=padded)
        self.assertEqual(set(layout.FAULTS), expected)
        self.assertEqual(len(expected), 24)


if __name__ == '__main__':
    unittest.main()
