"""Synthetic direct-root metadata only, without staging or booting."""
import unittest

if __package__:
    from . import linux_control, root_media
else:
    import linux_control, root_media


class OwnerArchive(unittest.TestCase):
    def setUp(self):
        self.files = {'/sbin/init': b'#!', '/a': b'x', '/b': b'x', '/dir': None}
        self.groups = (('/b', '/a'),)

    def test_exact_fields(self):
        options = dict(groups=self.groups, guest_links=(('/alias', 'a'),))
        baseline = root_media.expected(self.files, **options)
        owners = (('/dir', 10, 0xfffffffe), ('/alias', 0xabcdef01, 15),
                  ('/a', 42, 11), ('/b', 42, 11))
        expected = bytearray(baseline)
        for name, fields in ((b'dir', b'0000000afffffffe'), (b'alias', b'abcdef010000000f'),
                             (b'a', b'0000002a0000000b'), (b'b', b'0000002a0000000b')):
            start = baseline.index(name + b'\0') - 110
            self.assertEqual(baseline[start:start + 6], b'070701')
            self.assertEqual(baseline[start + 22:start + 38], b'0' * 16)
            expected[start + 22:start + 38] = fields
        self.assertEqual(root_media.expected(self.files, owners=owners, **options), expected)
        self.assertNotIn('/alias', self.files)

    def test_shared_inode(self):
        def archive(*owners):
            return root_media.expected(self.files, groups=self.groups, owners=owners)
        self.assertEqual(archive(), archive(('/a', 0, 0)))
        for owners in ((('/a', 1, 0),), (('/b', 0, 1),), (('/a', 1, 2), ('/b', 1, 3))):
            with self.assertRaises(ValueError):
                archive(*owners)

    def test_reject(self):
        self.files['/dev/null'] = b''
        row = ('/a', 1, 2)
        bad = [[row], (list(row),), (row, row), (row[:2],)]
        for path in ('/', '/sbin', '/missing', '/dev/null', 'a', b'/a'):
            bad.append(((path, 0, 0),))
        for value in (False, True, -1, 0xffffffff, 1 << 32, 1.0, '1', None):
            bad.extend([(('/a', value, 0),), (('/a', 0, value),)])
        for owners in bad:
            with self.subTest(owners=owners), self.assertRaises(ValueError):
                root_media.expected(self.files, owners=owners)
        with self.assertRaises(TypeError):
            linux_control.newc(self.files, owners=())


if __name__ == '__main__':
    unittest.main()
