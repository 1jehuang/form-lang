"""Inert leaf fragments only. No superblocks, volume or filesystem access."""
import unittest
from struct import pack, pack_into
from unittest.mock import patch

if __package__:
    from . import sector_faults as faults
else:
    import sector_faults as faults

media, cow = faults.media, faults.cow
P, L = media.PAGE, media.LEAF


class FaultTests(unittest.TestCase):
    def test_exact_bytes(self):
        slots = tuple(i * L for i in range(9))
        stripes = (12 * L, 21 * L)
        run = ((P, 32*P, 257, 131072), (33*P, 3*P, 260, 8251))
        buf = bytearray(30 * L)
        checks = pack('<I', media.crc32c(bytes(P))) * 35
        rows = {
            1: ((33*P, 168, 3*P), bytes(53)),
            2: ((260, 108, 0), bytes(53)),
            3: ((36*P, 199, 64*P), b''),
            5: (((1 << 64)-10, 128, P), checks),
            7: ((P, 192, 99*P), pack('<Q16x', 35*P)),
        }
        for row, (key, value) in rows.items():
            leaf = bytearray(L)
            # An earlier empty item prevents accidental first-item selection.
            pack_into('<I', leaf, 96, 2)
            pack_into('<QBQII', leaf, 101, 0, 1, 0, L-101, 0)
            pack_into('<QBQII', leaf, 126, *key, L-101-len(value), len(value))
            leaf[L-len(value):] = value
            pack_into('<I', leaf, 0, media.crc32c(leaf[32:]))
            for stripe in stripes:
                start = stripe + slots[row]
                buf[start:start+L] = leaf
        original = bytes(buf)
        eof = 33*P + 8251
        padded = bytearray(P)
        padded[59] = 1
        edits = {
            'user-byte': (None, None, None),
            'eof-padding': (5, L-4, pack('<I', media.crc32c(padded))),
            'checksum-key': (5, 135, pack('<Q', 2*P)),
            'regular-offset': (2, L-16, pack('<Q', P)),
            'data-ref': (1, L-12, pack('<Q', P)),
            'group-used': (7, L-24, pack('<Q', 36*P)),
            'free-gap': (3, 135, pack('<Q', 63*P)),
        }
        self.assertCountEqual(faults.FAULTS, edits)
        with patch.multiple(cow, BASE=P, END=100*P), patch.object(cow, 'sectors', return_value=run), \
                patch.object(media, '_STRIPES', stripes), patch.object(media, 'inspect',
                return_value=media.Snapshot(b'', 1, slots)):
            for name, (row, pos, value) in edits.items():
                with self.subTest(name=name):
                    expected = bytearray(original)
                    if name in ('user-byte', 'eof-padding'):
                        expected[eof - (name == 'user-byte')] = 1
                    if row is not None:
                        for stripe in stripes:
                            start = stripe + slots[row]
                            expected[start+pos:start+pos+len(value)] = value
                            crc = media.crc32c(expected[start+32:start+L])
                            pack_into('<I', expected, start, crc)
                    result = faults.damage(buf, name)
                    self.assertIsInstance(result, bytes)
                    self.assertEqual(buf, original)
                    self.assertTrue(result == expected)

    def test_invalid_requests(self):
        with self.assertRaisesRegex(ValueError, 'unknown fault'):
            faults.damage(b'', 'other')
        with patch.object(cow, 'sectors', return_value=((P, P, 257, P),)):
            with self.assertRaisesRegex(ValueError, 'padded'):
                faults.damage(b'', 'eof-padding')
