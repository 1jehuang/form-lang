"""Pure offline tar importer tests. No execution or host-side archive extraction."""
import gzip
import hashlib
import io
import lzma
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from compression import zstd

import rootfs


D, F, S, H = tarfile.DIRTYPE, tarfile.REGTYPE, tarfile.SYMTYPE, tarfile.LNKTYPE
TREE = [('etc', D), ('etc/release', F, b'x\0y'), ('issue', H, 'etc/release'),
        ('link', S, '/etc/release'), ('dev', D), ('proc', D)]


def tar(items):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w') as archive:
        for name, kind, *args in items:
            info = tarfile.TarInfo(name)
            info.type = kind
            if kind in (S, H):
                info.linkname, = args
            body = args[0] if kind == F else b''
            info.size = len(body)
            archive.addfile(info, io.BytesIO(body))
    return buf.getvalue()


class Rootfs(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name) / 'release'
        self.target = Path(tmp.name) / 'boot.cpio'

    def convert(self, blob, **kwargs):
        self.source.write_bytes(blob)
        return rootfs.convert(self.source, self.target, hashlib.sha256(blob).hexdigest(), **kwargs)

    def test_equivalent_exports(self):
        raw = tar(TREE)
        self.assertEqual(self.convert(raw)[0], 4)
        expected = self.target.read_bytes()
        self.assertEqual(self.target.stat().st_mode & 0o777, 0o400)
        self.assertEqual(expected.count(b'x\0y'), 2)
        self.assertIn(b'/etc/release', expected)
        prefixed = [('.', D)] + [('./' + name, *other) for name, *other in reversed(TREE)]
        aliases = [('dev/pts', D)] + [(path, S, target) for path, target in rootfs.DEV_ALIASES.items()]
        for data in (tar(prefixed), tar(TREE + aliases), gzip.compress(raw),
                     lzma.compress(raw), zstd.compress(raw)):
            self.target.unlink()
            self.assertEqual(self.convert(data), (4, len(expected)))
            self.assertEqual(self.target.read_bytes(), expected)

    def test_closed_namespace(self):
        for extra in [[('./etc', D)], [('./dev', D)], [('dev/console', tarfile.CHRTYPE)],
                      [('dev/fd', S, '/tmp')], [('dev/stdin', S, 'fd/1')], [('dev/pts/x', D)],
                      [('proc/mem', F, b'')], [('a', S, '/etc'), ('a/b', D)],
                      [('etc/x', S, '../../escape')], [('a', H, '/etc/release')],
                      [('a', H, 'link')], [('a', H, 'missing')], [('a', H, 'issue')],
                      [('missing/x', D)], [('etc//x', D)], [('./../x', D)],
                      [('/x', D)], [('./TRAILER!!!', D)], [('././alias', D)],
                      [('x', tarfile.FIFOTYPE)], [('x' * 256, D)]]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                self.convert(tar(TREE + extra))
            self.assertFalse(self.target.exists())

    def test_limits_and_no_publication(self):
        data = tar(TREE)
        self.source.write_bytes(data)
        for digest in ('0' * 64, 'A' * 64, '', hashlib.sha256(data).hexdigest() + '0'):
            with self.assertRaises(ValueError):
                rootfs.convert(self.source, self.target, digest)
        with self.assertRaisesRegex(ValueError, 'tar too large'):
            self.convert(gzip.compress(data), limit=len(data) - 1)
        copies = tar([('source', F, bytes(6000)), ('copy', H, 'source')])
        with self.assertRaises(ValueError):
            self.convert(copies, limit=len(copies))
        with self.assertRaises(EOFError):
            self.convert(gzip.compress(data)[:-1])
        self.assertFalse(self.target.exists())
        self.target.write_bytes(b'sentinel')
        with self.assertRaises(FileExistsError):
            self.convert(data)
        self.assertEqual(self.target.read_bytes(), b'sentinel')
        self.assertEqual(set(self.target.parent.iterdir()), {self.source, self.target})


if __name__ == '__main__':
    unittest.main()
