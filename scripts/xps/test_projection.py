import unittest

if __package__:
    from .linux_control import Mode, _member
else:
    from linux_control import Mode, _member


BOTH = ('/home', '/var/log')


class Projection(unittest.TestCase):
    def decode(self, archive, end):
        rows = []
        pos = 0
        while True:
            self.assertEqual(archive[pos:pos+6], b'070701')
            fields = [int(archive[i:i+8], 16) for i in range(pos+6, pos+110, 8)]
            start = pos + 110
            name = archive[start:start+fields[11]-1].decode()
            body = (start + fields[11] + 3) & ~3
            stop = body + fields[6]
            if name == 'TRAILER!!!':
                self.assertEqual(pos, end)
                self.assertEqual(fields[0], len(rows) + 1)
                self.assertFalse(any(archive[body:]))
                self.assertEqual(len(archive) % 512, 0)
                return rows
            rows.append((name, fields[0], fields[4], archive[body:stop]))
            pos = (stop + 3) & ~3

    def test_order(self):
        files = {'/home': None, '/var/log': Mode(None, 0o755), '/z': b'',
                 '/home/a': b'', '/home/d/b': b'', '/var/log/a': b'',
                 '/var/log/d/b': b'', '/home2': b'', '/var/logger': b''}
        result = _member(files, console=False, projections=BOTH)
        self.assertEqual(result, _member(dict(reversed(files.items())), console=False,
                                         projections=BOTH[::-1]))
        rows = self.decode(*result)
        self.assertEqual([r[0] for r in rows], [
            'home', 'var', 'var/log', 'home2', 'var/logger', 'z',
            'home/d', 'home/a', 'home/d/b', 'var/log/d', 'var/log/a', 'var/log/d/b'])
        self.assertEqual([r[1] for r in rows], list(range(1, 13)))
        for target in BOTH:
            rows = self.decode(*_member(files, console=False, projections=(target,)))
            self.assertEqual([r[0] for r in rows[-3:]],
                             [target[1:] + suffix for suffix in ('/d', '/a', '/d/b')])

    def test_links(self):
        groups = tuple((p + '/b', p + '/a') for p in ('', *BOTH))
        files = {name: b'x' for pair in groups for name in pair}
        files.update(dict.fromkeys(BOTH))
        rows = self.decode(*_member(files, console=False, projections=BOTH, groups=groups))
        for i in (3, 5, 7):
            self.assertEqual(rows[i][1:], (i+1, 2, b'x'))
            self.assertEqual(rows[i+1][1:], (i+1, 2, b''))
        for pair in (('/a', '/home/a'), ('/home/a', '/var/log/a'), ('/a', '/var/log/a')):
            with self.assertRaises(ValueError):
                _member(files, console=False, projections=BOTH, groups=(pair,))
        _member(files, console=False, groups=(('/a', '/home/a'),))

    def test_invalid(self):
        for bad in (None, [], '/home', ([],), (b'/home',), ('/home/',),
                    ('/var',), ('/home', '/home')):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                _member(dict.fromkeys(BOTH), console=False, projections=bad)
        with self.assertRaises(ValueError):
            _member(dict.fromkeys(BOTH), console=True, projections=BOTH)
        for files in ({'/home/a': b''}, {'/home': b''}, {'/home': Mode(None, 0o750)}):
            with self.assertRaises(ValueError):
                _member(files, console=False, projections=('/home',))

    def test_implicit_parent_counts(self):
        files = {'/var/log': None, **{f'/f{i}': b'' for i in range(4094)}}
        _member(files, console=False, projections=('/var/log',))
        files['/extra'] = b''
        with self.assertRaises(ValueError):
            _member(files, console=False, projections=('/var/log',))
        _member(files, console=False)


if __name__ == '__main__':
    unittest.main()
