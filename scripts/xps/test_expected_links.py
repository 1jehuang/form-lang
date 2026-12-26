"""In-memory newc oracle checks only."""
import unittest

if __package__:
    from . import linux_control as control, root_media
else:
    import linux_control as control
    import root_media


class ExpectedLinks(unittest.TestCase):
    def records(self, archive):
        pos = 0
        rows = []
        while True:
            header = archive[pos:pos + 110]
            self.assertRegex(header, rb'\A070701[0-9a-f]{104}\Z')
            fields = [int(header[i:i + 8], 16) for i in range(6, 110, 8)]
            pos += 110
            name = archive[pos:pos + fields[11]]
            self.assertTrue(name.endswith(b'\0'))
            pos = (pos + len(name) + 3) & -4
            data = archive[pos:pos + fields[6]]
            self.assertEqual(len(data), fields[6])
            pos = (pos + len(data) + 3) & -4
            rows.append((name[:-1].decode(), fields[0], fields[1], fields[4], data))
            if name == b'TRAILER!!!\0':
                self.assertEqual(archive[pos:], bytes(-pos % 512))
                return rows

    def test_order(self):
        init = b'#!x'
        files = {'/sbin/init': init, '/a': control.Mode(init, 0o755), '/b': b'',
                 '/c': init, '/d': b'', '/z': init}
        groups = (('/z', '/sbin/init', '/a'), ('/d', '/b'))
        archive = root_media.expected(files, groups=groups)
        self.assertEqual(archive, root_media.expected(dict(reversed(files.items())),
                         groups=tuple(g[::-1] for g in reversed(groups))))
        self.assertEqual(self.records(archive), [
            ('sbin', 1, 0o40755, 2, b''), ('a', 2, 0o100755, 3, init),
            ('b', 3, 0o100644, 2, b''), ('c', 4, 0o100755, 1, init),
            ('d', 3, 0o100644, 2, b''), ('sbin/init', 2, 0o100755, 3, b''),
            ('z', 2, 0o100755, 3, b''), ('TRAILER!!!', 8, 0, 1, b'')])
        plain = self.records(root_media.expected(files))
        self.assertEqual([row[1] for row in plain], list(range(1, 9)))
        self.assertEqual(plain[5][3:], (1, init))

    def test_limit(self):
        paths = tuple(f'/{n}' for n in range(129))
        files = dict.fromkeys(paths, b'x')
        archive, _ = control._member(files, console=False, groups=(paths[:128],))
        rows = self.records(archive)
        self.assertEqual(sum(row[3] == 128 for row in rows), 128)
        with self.assertRaises(ValueError):
            control._member(files, console=False, groups=(paths,))

    def test_reject(self):
        pair = ('/a', '/b')
        files = {'/a': b'x', '/b': b'x', '/c': b'x', '/sbin/init': b'#!x'}
        for groups in (None, [], [pair], (list(pair),), ((),), (('/a',),),
                       (('/a', '/a'),), (pair, ('/c', '/b')), (('/a', '/missing'),),
                       (('/a', '/sbin'),), (('/a', b'/b'),), (('/a', []),)):
            with self.subTest(groups=groups), self.assertRaises(ValueError):
                root_media.expected(files, groups=groups)
        for obj in (None, control.Mode(None, 0o755), control.Link('x'), b'y',
                    control.Mode(b'x', 0o600), bytearray(b'x')):
            with self.subTest(obj=obj), self.assertRaises(ValueError):
                control._member({**files, '/b': obj}, console=False, groups=(pair,))
        for other in ('/dev/console', '/dev/null', '/dev', '/sbin', '/sbin/init'):
            with self.subTest(other=other), self.assertRaises(ValueError):
                control.newc(files, groups=(('/a', other),))
        with self.assertRaises(ValueError):
            control.newc({**files, '/b': control.Mode(b'x', 0o644)}, groups=(pair,))

    def test_console_archive(self):
        files = {'/init': b'#!abc', '/entry': b'#!abc', '/copy': b'#!abc'}
        rows = self.records(control.newc(files, groups=(('/init', '/entry'),)))
        self.assertEqual(rows[1:3], [('dev/console', 2, 0o20600, 1, b''),
                                     ('dev/null', 3, 0o20600, 1, b'')])
        self.assertEqual(rows[3:6], [('copy', 4, 0o100755, 1, b'#!abc'),
                                     ('entry', 5, 0o100755, 2, b'#!abc'),
                                     ('init', 5, 0o100755, 2, b'')])


if __name__ == '__main__':
    unittest.main()
