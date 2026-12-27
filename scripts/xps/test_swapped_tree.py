"""Synthetic Linux inventory checks."""
from hashlib import sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_tree
else:
    import cow_tree


def digest(data):
    return sha256(data).hexdigest().encode('ascii')


@patch.object(cow_tree.cow_linux, '_check_image')
@patch.object(cow_tree.cow_linux, '_control', return_value=b'archive')
class SwappedTree(unittest.TestCase):
    update = bytes(range(256)) * 8192

    def test_inventory(self, control, check):
        expected = [
            b'/mnt/profile 41ed 1000 166 1',
            b'/mnt/profile/cache 41ed 1234 90 1',
            b'/mnt/profile/cache/latest a1ff 0 0 1 21',
            b'/mnt/profile/cache/latest -> ../../profile/current',
            b'/mnt/profile/cache/value 81a4 70001 80001 1 2097152',
            digest(self.update) + b'  /mnt/profile/cache/value',
            b'/mnt/profile/current a1ff 1002 1003 1 11',
            b'/mnt/profile/current -> cache/value',
            b'/mnt/run 41ed 0 0 1',
            b'/mnt/run/session 41ed 0 81 1',
            b'/mnt/run/session/value 81a4 65537 65539 1 10',
            digest(b'new child\n') + b'  /mnt/run/session/value',
            b'/mnt/run/value 81a4 0 0 1 8',
            digest(b'sibling\n') + b'  /mnt/run/value',
        ]
        cow_tree.verify_swapped('work', b'image', self.update)
        control.assert_called_once_with(cow_tree.cow_linux._START + cow_tree._LIST,
                                        ('/usr/bin/readlink',))
        check.assert_called_once_with('work', b'image', b'archive', expected, data_bytes=2097152)

    def test_bad_updates(self, control, check):
        for bad in (None, bytearray(self.update), self.update[:-1], self.update + b'x'):
            with self.assertRaises(ValueError):
                cow_tree.verify_swapped(None, None, bad)
        control.assert_not_called()
        control.return_value = b'prefix' + self.update
        with self.assertRaises(ValueError):
            cow_tree.verify_swapped(None, None, self.update)
        check.assert_not_called()


if __name__ == '__main__':
    unittest.main()
