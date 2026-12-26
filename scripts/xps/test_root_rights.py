"""Offline direct-tree contracts. No image creation or guest execution."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import linux_control as control, root_media as root
else:
    import linux_control as control
    import root_media as root

Mode = control.Mode
Link = control.Link
INIT = {'/sbin/init': b'#!'}
EXEC = (0o500, 0o550, 0o555, 0o700, 0o750, 0o755)
READ = (0o400, 0o440, 0o444, 0o600, 0o640, 0o644)


def records(blob):
    offset = 0
    while blob[offset:offset+6] == b'070701':
        header = blob[offset+6:offset+110]
        values = [int(header[i:i+8], 16) for i in range(0, 104, 8)]
        offset += 110
        name = blob[offset:offset+values[11]-1]
        if name == b'TRAILER!!!':
            return
        offset = (offset + values[11] + 3) & ~3
        yield name, (*values[1:5], blob[offset:offset+values[6]])
        offset = (offset + values[6] + 3) & ~3
    raise AssertionError('missing trailer')


class Rights(unittest.TestCase):
    def test_baseline(self):
        files = INIT | {'/a': None, '/x': b'x', '/bin': Link('usr/bin')}
        self.assertEqual(sha256(control.newc(files)).hexdigest(),
                         '36d97ba2107ef9a91abe7f369e644c2b0be8e323f7bd7ab7b458c04b28de0207')
        self.assertEqual(sha256(root.expected(files)).hexdigest(),
                         '13bc1131c0af2160a076b0e40570ae535ef801d5d33ca22cefadfa6dafed4665')
        for files in ({'/é': b''}, {'/x': Mode(None, 0o755)}, {'/x': Mode(b'', 0o644)}):
            with self.assertRaises(ValueError):
                control.newc(files)

    def test_modes(self):
        for data, allowed in ((None, EXEC), (b'#!', EXEC), (b'\x7fELF', EXEC), (b'data', READ)):
            for bits in range(0o10000):
                entry = Mode(data, bits)
                if bits not in allowed:
                    with self.assertRaises(ValueError):
                        control._entry(entry)
                    continue
                tree = dict(records(root.expected(INIT | {'/x': entry})))
                kind, links = (0o40000, 2) if data is None else (0o100000, 1)
                self.assertEqual(tree[b'x'], (kind | bits, 0, 0, links, data or b''))

    def test_rejected(self):
        for obj in (Mode(b'', 0o100644), Mode(None, -1), Mode(b'', float(0o644)),
                    Mode(Link('bin'), 0o755), Mode(bytearray(), 0o644), Link('../x')):
            with self.assertRaises(ValueError):
                root.expected(INIT | {'/bin': obj})
        for parent in (Mode(b'', 0o600), Link('usr/bin'), b''):
            with self.assertRaises(ValueError):
                root.expected(INIT | {'/bin/x': None, '/bin': parent})
        with self.assertRaises(ValueError):
            root.expected({'/sbin/init': Mode(b'#!', 0o755)})
        with self.assertRaises(ValueError):
            Link('é')

    def test_names(self):
        names = ['é', 'e\u0301', 'z', '雪', 'é'*127+'a']
        files = INIT | {'/'+n: b'' for n in names}
        self.assertEqual(list(dict(records(root.expected(files)))),
                         [b'sbin'] + sorted(n.encode() for n in names + ['sbin/init']))
        limit = ('/' + 'a'*255)*15 + '/' + 'é'*127
        root.expected(INIT | {limit: None})
        for path in (limit+'x', '/'+ 'é'*128, '/\udcff', b'/\xff', '/x\n', '/\x80',
                     '/雪/../x', '/雪//x', '/雪/.', '/雪/', '/TRAILER!!!/é'):
            with self.assertRaises(ValueError):
                root.expected(INIT | {path: b''})

    @patch.object(root, 'run', side_effect=AssertionError('external execution'))
    def test_private_tree(self, run):
        files = INIT | {'/bin': Link('usr/bin'), '/usr/bin': Mode(None, 0o500)}
        for i, (directory, regular) in enumerate(zip(EXEC, READ)):
            base = f'/usr/bin/雪{i}'
            files[base] = Mode(None, directory)
            files[base+'/x'] = Mode(b'data', regular)
            files[base+'/e'] = Mode(b'#!', directory)
        archive = dict(records(root.expected(files)))
        with TemporaryDirectory() as tmp:
            tree = Path(tmp) / '@'
            tree.mkdir()
            with self.assertRaisesRegex(RuntimeError, 'inert'):
                with root._source_tree(tree, files):
                    self.assertEqual(tree.stat().st_mode, 0o40755)
                    for name, (mode, _, _, _, data) in archive.items():
                        path = tree / name.decode()
                        self.assertEqual(path.lstat().st_mode, mode)
                        if mode == 0o120777:
                            self.assertEqual(str(path.readlink()), 'usr/bin')
                        elif mode & 0o170000 == 0o100000:
                            self.assertEqual(path.read_bytes(), data)
                    raise RuntimeError('inert')
            for name, (mode, *_) in archive.items():
                if mode & 0o170000 == 0o40000:
                    self.assertEqual((tree / name.decode()).lstat().st_mode, 0o40755)
        run.assert_not_called()


if __name__ == '__main__':
    unittest.main()
