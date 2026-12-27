"""Offline exchanged-tree receipt tests. No guest, disk or host identity."""
from hashlib import sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_tree
else:
    import cow_tree

linux = cow_tree.cow_linux
UPDATE = bytes(range(256)) * 8192


class ExchangeTests(unittest.TestCase):
    def test_inventory(self):
        before = cow_tree._rows(UPDATE, initial=False, reassigned=True)
        rows = before.copy()
        for index, path, owner, body in (
                (2, b'/mnt/profile/cache/value', b'65537 65539', b'new child\n'),
                (10, b'/mnt/run/session/value', b'70001 80001', UPDATE)):
            rows[index] = path + b' 81a4 ' + owner + b' 1 %d' % len(body)
            rows[index + 1] = sha256(body).hexdigest().encode() + b'  ' + path
        with patch.object(linux, '_control', return_value=b'archive') as control, \
                patch.object(linux, '_check_image') as check:
            cow_tree.verify_exchanged(None, b'image', UPDATE)
            control.assert_called_once_with(linux._START + cow_tree._LIST, ('/usr/bin/readlink',))
            check.assert_called_once_with(None, b'image', b'archive', rows, data_bytes=2097152)
            expected = check.call_args.args[3]
            cow_tree.verify_reassigned(None, b'image', UPDATE)
            check.assert_called_with(None, b'image', b'archive', before, data_bytes=2097152)

        def receipt(actual):
            out = b'\n'.join([b'Linux version synthetic test',
                              b'found 2260992 bytes used, no error found',
                              b'total csum bytes: 2048', b'total tree bytes: 163840',
                              b'file data blocks allocated: 2097152', b'referenced 2097152',
                              b'BTRFS CHECK OK', b'BTRFS FILES', *actual,
                              b'BTRFS END', b'FORM CONTROL DONE'])
            with patch.object(linux, 'os') as system:
                system.uname.return_value.release = 'synthetic'
                linux._receipt(out, expected, data_bytes=2097152)

        receipt(rows)
        for bad in (before, rows[::-1], rows[:-1], rows + rows[:1]):
            with self.assertRaises(ValueError):
                receipt(bad)
        for i in (2, 10):
            for field in (0, 2, 3, 5):
                parts = rows[i].split()
                parts[field] += b'1'
                with self.subTest(row=i, field=field), self.assertRaises(ValueError):
                    receipt(rows[:i] + [b' '.join(parts)] + rows[i + 1:])
        for i in (3, 5, 9, 11):
            bad = rows.copy()
            bad[i] = (b'0' if rows[i][:1] != b'0' else b'1') + rows[i][1:] if i in (3, 11) else rows[i][:-1] + b'x'
            with self.subTest(row=i), self.assertRaises(ValueError):
                receipt(bad)

    def test_challenge(self):
        with patch.object(linux, '_control', return_value=UPDATE) as control, \
                patch.object(linux, '_check_image') as check:
            for bad in (UPDATE[:-1], UPDATE + b'x', bytearray(UPDATE)):
                with self.assertRaises(ValueError):
                    cow_tree.verify_exchanged(None, None, bad)
            control.assert_not_called()
            with self.assertRaises(ValueError):
                cow_tree.verify_exchanged(None, None, UPDATE)
            check.assert_not_called()


if __name__ == '__main__':
    unittest.main()
