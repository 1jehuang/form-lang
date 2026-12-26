"""Inert controls for the directory exchange, with synthetic serial lines only."""
from hashlib import sha256
from struct import pack_into
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_linux, cow_tree, cow_tree_faults as faults
else:
    import cow_linux, cow_tree, cow_tree_faults as faults


TOKEN = b'0123456789abcdef' * 2 + b'\n'
UPDATE = bytes(range(256)) * 8


def digest(data):
    return sha256(data).hexdigest().encode('ascii')


ANSWER = digest(TOKEN) + b'  /mnt/profile/cache/value\n'


def inventory(initial):
    rows = [b'/mnt/profile 41ed 0 0 1']
    if initial:
        rows += [b'/mnt/profile/answer 81a4 0 0 1 91',
                 digest(ANSWER) + b'  /mnt/profile/answer']
    rows += [b'/mnt/profile/cache 41ed 0 0 1',
             b'/mnt/profile/cache/value 81a4 0 0 1 ' + (b'33' if initial else b'2048'),
             digest(TOKEN if initial else UPDATE) + b'  /mnt/profile/cache/value',
             b'/mnt/profile/current a1ff 0 0 1 11',
             b'/mnt/profile/current -> cache/value',
             b'/mnt/run 41ed 0 0 1']
    if initial:
        rows.append(b'/mnt/run/empty 41ed 0 0 1')
    else:
        rows += [b'/mnt/run/session 41ed 0 0 1',
                 b'/mnt/run/session/latest a1ff 0 0 1 21',
                 b'/mnt/run/session/latest -> ../../profile/current',
                 b'/mnt/run/session/value 81a4 0 0 1 10',
                 digest(b'new child\n') + b'  /mnt/run/session/value']
    return rows + [b'/mnt/run/value 81a4 0 0 1 8', digest(b'sibling\n') + b'  /mnt/run/value']


class TreeTests(unittest.TestCase):
    def test_answer(self):
        self.assertEqual(cow_tree.answer(TOKEN), ANSWER)
        for bad in (TOKEN.upper(), TOKEN[:-1], TOKEN[1:], TOKEN + b'\n',
                    b'g' + TOKEN[1:], bytearray(TOKEN), TOKEN.decode()):
            with self.assertRaises(ValueError):
                cow_tree.answer(bad)

    def test_populate(self):
        self.check_serial(True)

    def test_verify(self):
        self.check_serial(False)

    @patch.object(cow_linux.os, 'uname', return_value=SimpleNamespace(release='test'))
    def check_serial(self, initial, _uname):
        rows = inventory(initial)
        content = TOKEN if initial else UPDATE
        expected = cow_tree._rows(content, initial=initial)
        self.assertEqual(expected, rows)
        summary = b'found 163840 bytes used, no error found'
        lines = [b'Linux version test synthetic']
        if initial:
            lines += [summary, b'BTRFS EDITED']
        lines += [summary, b'BTRFS CHECK OK', b'BTRFS FILES', *rows,
                  b'BTRFS END', b'FORM CONTROL DONE']
        serial = b'\n'.join(lines) + b'\n'

        def check(out):
            cow_linux._receipt(out, expected, exchange=initial)

        check(serial)
        check(serial.replace(b'\n', b'\r\n'))
        replacements = [
            (rows[0], rows[0] + b'\n' + rows[0]),
            (b'-> cache/value', b'-> /run/value'),
            (b'a1ff 0 0 1 11', b'a1ff 0 0 1 12'),
            (b'81a4 0 0', b'81a4 1 0'),
            (b'\n'.join(rows[-2:]) + b'\n', b''),
            (digest(content), digest(b'sibling\n')),
            (b'BTRFS END', b'/mnt/.hidden 41ed 0 0 1\nBTRFS END'),
            (b'BTRFS END', b'noise\nBTRFS END'),
            (b'\n'.join(rows), b'\n'.join(inventory(not initial))),
            (b'Linux version test', b'Linux version stale'),
            (b'BTRFS CHECK OK', b'BTRFS FILES'),
            (b'BTRFS FILES', b'BTRFS FILES\rX'),
            (b'FORM CONTROL DONE', b'FORM CONTROL DONE\nextra'),
            (b'FORM CONTROL DONE', b''),
        ]
        if initial:
            replacements.append((b'BTRFS EDITED\n', b''))
        else:
            replacements += [(b'../../profile/current', b'../profile/current'),
                             (digest(b'new child\n'), digest(content)),
                             (rows[0], rows[0] + b'\n' + inventory(True)[1])]
        for old, new in replacements:
            with self.subTest(old=old):
                self.assertIn(old, serial)
                with self.assertRaises(ValueError):
                    check(serial.replace(old, new, 1))
        with self.assertRaises(ValueError):
            cow_linux._receipt(serial, expected, exchange=not initial)

    def test_damage_inputs(self):
        self.assertEqual(len(set(faults.CASES)), len(faults.CASES))
        for name in (*faults.CASES, 'unknown'):
            with self.assertRaises(ValueError):
                faults.damage(b'', name)
        block = bytearray(128)
        pack_into('<I', block, 96, 1)
        pack_into('<QBQII', block, 101, 256, 12, 256, 25, 2)
        self.assertEqual(dict(faults._items(block)), {(256, 12, 256): bytes(2)})
        for pos in (24, 26):
            pack_into('<I', block, 118, pos)
            with self.assertRaises(ValueError):
                list(faults._items(block))


if __name__ == '__main__':
    unittest.main()
