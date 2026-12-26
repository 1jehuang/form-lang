import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import linux_nvme_files as nv
else:
    import linux_nvme_files as nv


class Archive(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('TMPDIR'))
        self.addCleanup(tmp.cleanup)
        anchor = Path(tmp.name)
        self.release = SimpleNamespace(release='6.17.1-test+1')
        for mock in (patch.object(nv, '_ANCHOR', anchor),
                     patch.object(nv, '_UID', anchor.stat().st_uid),
                     patch.object(nv.os, 'uname', return_value=self.release)):
            mock.start()
            self.addCleanup(mock.stop)
        self.root = anchor / 'usr/lib/modules' / self.release.release
        self.expected = {}
        paths = []
        for i, name in enumerate(('nvme-keyring', 'nvme-auth', 'nvme-core', 'nvme')):
            leaf = name + '.ko.zst'
            rel = 'kernel/drivers/nvme/' + ('common/' if i < 2 else 'host/') + leaf
            paths.append(rel)
            self.file = self.root / rel
            self.file.parent.mkdir(parents=True, exist_ok=True)
            data = b'\x28\xb5\x2f\xfd\0' + bytes([i])
            self.file.write_bytes(data)
            self.expected['/drivers/' + leaf] = data
        k, a, c, n = paths
        self.lines = [f'{k}:', f'{a}:', f'{c}: {a} {k}', f'{n}: {c} {k} {a}']
        self.dep = self.root / 'modules.dep'
        self.dep.write_text('\n'.join(self.lines + ['unrelated: other']))

    def test_exact(self):
        self.assertEqual(nv.ORDER, tuple(self.expected))
        self.assertEqual(nv.files(), self.expected)

    def test_closure(self):
        for i, line in enumerate(self.lines):
            for replacement in ('', line + '\n' + line, line + ' extra',
                                line + ' ' + line.split()[-1], line.split(':')[0]):
                lines = self.lines.copy()
                lines[i] = replacement
                self.dep.write_text('\n'.join(lines))
                with self.assertRaises(ValueError):
                    nv.files()

    def test_release(self):
        for bad in ('', '..', '6/../x', '6\n', '6' * 65):
            self.release.release = bad
            with self.assertRaises(ValueError):
                nv.files()

    def test_permissions(self):
        with patch.object(nv, '_UID', -1), self.assertRaises(ValueError):
            nv.files()
        for path in (self.root.parent, self.file.parent, self.file, self.dep):
            mode = path.stat().st_mode
            path.chmod(mode | 0o022)
            with self.assertRaises(ValueError):
                nv.files()
            path.chmod(mode)

    def test_links(self):
        for path in (self.dep, self.file, self.file.parent, self.root.parent):
            moved = path.rename(path.with_name('original'))
            path.symlink_to(moved)
            with self.assertRaises((ValueError, OSError)):
                nv.files()
            path.unlink()
            moved.rename(path)

    def test_content(self):
        for data in (b'', b'wrong', b'\x28\xb5\x2f\xfd'):
            self.file.write_bytes(data)
            with self.assertRaises(ValueError):
                nv.files()
        for path in (self.file, self.dep):
            with path.open('r+b') as stream:
                stream.truncate(nv._LIMIT + 1)
            with self.assertRaisesRegex(ValueError, 'invalid size'):
                nv.files()
        self.dep.unlink()
        self.dep.mkdir()
        with self.assertRaises(ValueError):
            nv.files()


if __name__ == '__main__':
    unittest.main()
