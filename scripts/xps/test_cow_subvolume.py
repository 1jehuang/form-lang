"""Pure synthetic controls. Never create a disk, inspect the host or boot Linux."""
from hashlib import sha256
from struct import pack
import unittest

if __package__:
    from . import cow_subvolume as sub
else:
    import cow_subvolume as sub


_MARKER = b'0123456789abcdef' * 2 + b'\n'
_REPLY = _MARKER[31::-1] + b'\n'


def _rows(reply):
    files = [('marker', _MARKER)]
    if reply:
        files.append(('tmpfile', _REPLY))
    rows = []
    for name, value in files:
        path = b'/mnt/' + name.encode()
        rows.extend((path + b' 33 644 0 0', sha256(value).hexdigest().encode() + b'  ' + path))
    return rows


def _lines(reply=True):
    return [b'[    0.000000] Linux version fixture.1 test',
            b'found 180224 bytes used, no error found', b'BTRFS CHECK OK',
            b'BTRFS TOP 5', b'BTRFS CHILD 256 /mnt/@', b'BTRFS TOP END',
            b'BTRFS SELECTED 256', b'BTRFS FILES', *_rows(reply),
            b'BTRFS END', b'FORM CONTROL DONE']


class Subvolume(unittest.TestCase):
    def test_receipt(self):
        for reply in (False, True):
            lines = _lines(reply)
            for newline in (b'\n', b'\r\n'):
                sub._receipt(newline.join(lines) + newline, _rows(reply), b'fixture.1')
            with self.assertRaises(ValueError):
                sub._receipt(b'\n'.join(lines), _rows(not reply), b'fixture.1')

    def test_missing_duplicate_reordered_changed(self):
        lines = _lines()
        for i, row in enumerate(lines):
            for patch in ([], [row, row], [b'!' + row], [row + b'\rX']):
                altered = lines[:i] + patch + lines[i+1:]
                with self.subTest(index=i, patch=patch), self.assertRaises(ValueError):
                    sub._receipt(b'\n'.join(altered), _rows(True), b'fixture.1')
            if i:
                altered = lines[:i-1] + [row, lines[i-1]] + lines[i+1:]
                with self.assertRaises(ValueError):
                    sub._receipt(b'\n'.join(altered), _rows(True), b'fixture.1')

    def test_extra_rows_wrong_ids_or_digest(self):
        out = b'\n'.join(_lines())
        for old, new in ((b'fixture.1', b'fixtureX1'), (b'180224', b'163840'),
                         (b'TOP 5', b'TOP 256'), (b'CHILD 256', b'CHILD 257'),
                         (b'SELECTED 256', b'SELECTED 5'), (b'/mnt/@', b'/mnt/@home'),
                         (b'TOP 5', b'TOP 5\nextra'), (b'FILES', b'FILES\nextra'),
                         (b'644', b'600'), (b'33 ', b'32 '), (b'0 0', b'0 1'),
                         (b'CHECK OK', b'CHECK OK\n/mnt/.extra'),
                         (_rows(True)[1][:64], _rows(True)[3][:64]), (b'DONE', b'DONE\nextra')):
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                sub._receipt(out.replace(old, new), _rows(True), b'fixture.1')

    def test_expected_files(self):
        sub._validate({'marker': _MARKER})
        sub._validate({'marker': _MARKER, 'tmpfile': _REPLY})
        for files in (None, {}, {'tmpfile': _REPLY}, {'marker': _MARKER, 'extra': _REPLY},
                      {'marker': _MARKER[:-1]}, {'marker': _MARKER.decode()},
                      {'marker': _MARKER, 'tmpfile': _REPLY.upper()}):
            with self.assertRaises(ValueError):
                sub._validate(files)

    def test_root_binding(self):
        ref = pack('<QQHc', 256, 2, 1, b'@')
        default = pack('<QBQQHHB', 5, 132, (1 << 64)-1, 9, 0, 7, 2) + b'default'
        entry = pack('<QBQQHHB', 256, 132, 0, 9, 0, 1, 2) + b'@'
        roots = {(6, 84, 2378154706): default, (5, 156, 256): ref, (256, 144, 5): ref}
        top = {(256, 1, 0): b'', (256, 12, 256): b'',
               (256, 84, 512897553): entry, (256, 96, 2): entry}
        sub._profile(roots, top)
        for table in (roots, top):
            for key, value in list(table.items()):
                del table[key]
                with self.assertRaises(ValueError):
                    sub._profile(roots, top)
                if value:
                    table[key] = bytes([value[0] ^ 1]) + value[1:]
                    with self.assertRaises(ValueError):
                        sub._profile(roots, top)
                table[key] = value
        with self.assertRaises(ValueError):
            sub._profile(roots, {**top, (256, 96, 3): entry})

    def test_packed_items(self):
        header = bytes(96) + pack('<I', 2) + b'\0'
        first = pack('<QBQII', 5, 156, 256, 51, 1)
        second = pack('<QBQII', 256, 144, 5, 50, 1)
        block = header + first + second + b'ba'
        self.assertEqual(sub._items(block, 2), {(5, 156, 256): b'a', (256, 144, 5): b'b'})
        for bad in (block[:-1], block + b'x', header + second + first + b'ba',
                    header + first + first + b'ba', bytes(len(block))):
            with self.assertRaises(ValueError):
                sub._items(bad, 2)


if __name__ == '__main__':
    unittest.main()
