"""Synthetic direct-root archive checks. No disk staging or guest required."""
import inspect
import unittest

if __package__:
    from . import linux_control as lc, root_media as rm
else:
    import linux_control as lc
    import root_media as rm


def records(blob):
    offset = 0
    while True:
        if blob[offset:offset + 6] != b'070701':
            raise ValueError('bad magic')
        fields = [int(blob[i:i + 8], 16) for i in range(offset + 6, offset + 110, 8)]
        start = offset + 110
        name = blob[start:start + fields[11] - 1].decode()
        if name == 'TRAILER!!!':
            return
        yield name, fields
        offset = ((start + fields[11] + 3) & ~3) + fields[6]
        offset = (offset + 3) & ~3


class Observations(unittest.TestCase):
    files = {'/sbin/init': b'#!test', '/a': b'x', '/b': b'x', '/d': None}
    groups = (('/b', '/a'),)

    def test_headers(self):
        baseline = rm.expected(self.files)
        for f, d in ((0o660, 0o770), (0o664, 0o775)):
            modes = (('/a', f), ('/b', f), ('/d', d))
            owners = (('/a', 11, 12), ('/b', 11, 12), ('/d', 21, 22))
            entries = dict(records(rm.expected(self.files, groups=self.groups,
                                               observed_modes=modes, owners=owners)))
            self.assertEqual(entries['a'][:5], entries['b'][:5])
            self.assertEqual(entries['a'][1:5], [0o100000 | f, 11, 12, 2])
            self.assertEqual(entries['d'][1:4], [0o40000 | d, 21, 22])
            self.assertEqual([entries[k][6] for k in 'ab'], [1, 0])
        self.assertEqual(rm.expected(self.files), baseline)

    def test_reject(self):
        pair = ('/a', 0o660)
        files = dict(self.files, **{'/bin': lc.Link('usr/bin'), '/elf': b'\x7fELF',
                                    '/wrapped': lc.Mode(b'x', 0o644)})
        for bad in (None, [], [pair], (list(pair),), ((),), (pair, pair),
                    ((True, 0o660),), (('/a', True),), (('/a', 432.0),),
                    (('/a', 0o770),), (('/d', 0o660),), (('/sbin', 0o775),),
                    (('/a', 0o666),), (('/d', 0o777),), (('/a', 0o4660),)):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                rm.expected(files, observed_modes=bad)
        for path in ('/bin', '/elf', '/wrapped', '/sbin/init', '/missing', '/guest'):
            with self.subTest(path=path), self.assertRaises(ValueError):
                rm.expected(files, guest_links=(('/guest', 'a'),), observed_modes=((path, 0o660),))
        for path in ('/dev', '/dev/null', '/dev/console', '/not-log/a', '/init', '/initrd',
                     '/not-home', '/not-selected', '/TRAILER!!!', '/a/../b', '//a', 'a'):
            with self.subTest(path=path), self.assertRaises(ValueError):
                lc._member({path: b'x'}, console=False, observed_modes=((path, 0o660),))

    def test_identity(self):
        a, b = ('/a', 0o660), ('/b', 0o660)
        for modes, owners in (((a,), ()), ((a, ('/b', 0o664)), ()), ((a, b), (('/a', 1, 2),))):
            with self.assertRaises(ValueError):
                rm.expected(self.files, groups=self.groups, observed_modes=modes, owners=owners)
        for target in ('/home', '/var/log'):
            files = {**self.files, target: None, target + '/x': b'x'}
            with self.assertRaises(ValueError):
                rm.expected(files, projections=(target,), observed_modes=((target, 0o775),))
            with self.assertRaises(ValueError):
                rm.expected(files, projections=(target,), groups=(('/a', target + '/x'),),
                            observed_modes=(a, (target + '/x', 0o660)))

    def test_isolation(self):
        for fn in (rm.prepare, rm._prepare, rm._source_tree, lc.newc):
            self.assertNotIn('observed_modes', inspect.signature(fn).parameters)
        with self.assertRaises(ValueError):
            lc._member(self.files, console=True, observed_modes=(('/a', 0o660),))
        for mode in (0o660, 0o664, 0o770, 0o775):
            obj = lc.Mode(None if mode in (0o770, 0o775) else b'x', mode)
            with self.assertRaises(ValueError):
                lc._entry(obj)
            with self.assertRaises(ValueError):
                lc.newc({'/x': obj})


if __name__ == '__main__':
    unittest.main()
