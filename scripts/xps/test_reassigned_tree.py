"""Synthetic final tree inventories only. Never start a guest."""
from hashlib import sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_tree as tree
else:
    import cow_tree as tree


UPDATE = bytes(range(256)) * 8192


def digest(data):
    return sha256(data).hexdigest().encode('ascii')


FINAL = [
    b'/mnt/profile 41ed 1000 166 1',
    b'/mnt/profile/cache 41ed 0 81 1',
    b'/mnt/profile/cache/value 81a4 70001 80001 1 2097152',
    digest(UPDATE) + b'  /mnt/profile/cache/value',
    b'/mnt/profile/current a1ff 1002 1003 1 11',
    b'/mnt/profile/current -> cache/value',
    b'/mnt/run 41ed 0 0 1',
    b'/mnt/run/session 41ed 1234 90 1',
    b'/mnt/run/session/latest a1ff 0 0 1 21',
    b'/mnt/run/session/latest -> ../../profile/current',
    b'/mnt/run/session/value 81a4 65537 65539 1 10',
    digest(b'new child\n') + b'  /mnt/run/session/value',
    b'/mnt/run/value 81a4 0 0 1 8',
    digest(b'sibling\n') + b'  /mnt/run/value',
]


class ReassignedTree(unittest.TestCase):
    def setUp(self):
        for module, name in ((tree.cow_linux, '_control'), (tree.cow_linux, '_check_image'),
                             (tree.cow_media, 'inspect')):
            mock = patch.object(module, name)
            setattr(self, name, mock.start())
            self.addCleanup(mock.stop)
        self._control.return_value = b'archive'
        self.inspect.side_effect = AssertionError('unexpected direct inspect')

    def test_read_only_inventory(self):
        tree.verify_reassigned(None, b'image', UPDATE)
        self._control.assert_called_once_with(tree.cow_linux._START + tree._LIST,
                                              ('/usr/bin/readlink',))
        self._check_image.assert_called_once_with(None, b'image', b'archive', FINAL,
                                                  data_bytes=2097152)

    def test_invalid_updates(self):
        for bad in (UPDATE[:-1], UPDATE + b'x', bytearray(UPDATE), None):
            with self.assertRaises(ValueError):
                tree.verify_reassigned(None, b'image', bad)
        self._control.assert_not_called()
        self._control.return_value = b'prefix' + UPDATE + b'suffix'
        with self.assertRaises(ValueError):
            tree.verify_reassigned(None, b'image', UPDATE)
        self._check_image.assert_not_called()

    def test_incompatible_modes(self):
        for initial, owned in ((True, False), (False, True), (True, True)):
            with self.assertRaises(ValueError):
                tree._rows(b'a' * 32 + b'\n', initial=initial, owned=owned, reassigned=True)

    def test_original_modes(self):
        ordinary = FINAL.copy()
        for i in (0, 1, 2, 4, 7, 10):
            fields = ordinary[i].split()
            fields[2:4] = [b'0', b'0']
            ordinary[i] = b' '.join(fields)
        self.assertEqual(tree._rows(UPDATE, initial=False), ordinary)
        owned = ordinary.copy()
        owned[:3] = [b'/mnt/profile 41ed 1000 100 1', FINAL[1],
                     b'/mnt/profile/cache/value 81a4 70000 80000 1 2097152']
        owned[4] = b'/mnt/profile/current a1ff 1001 1002 1 11'
        self.assertEqual(tree._rows(UPDATE, initial=False, owned=True), owned)


if __name__ == '__main__':
    unittest.main()
