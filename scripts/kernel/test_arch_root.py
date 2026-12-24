"""Offline regression tests. Supply ARCH_BOOTSTRAP for the pinned release test."""
import hashlib
import io
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import arch_root as arch


DIR = tarfile.DIRTYPE
LINK = tarfile.SYMTYPE
HARD = tarfile.LNKTYPE
FILE = tarfile.REGTYPE


def synthetic(*members):
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode='w') as archive:
        for name, kind, *target in [(arch.ROOT, DIR), *members]:
            item = tarfile.TarInfo(name)
            item.type = kind
            item.mode = 0o755
            if target:
                item.linkname, = target
            data = b'a\0b' if kind == FILE else b''
            item.size = len(data)
            archive.addfile(item, io.BytesIO(data))
    raw.seek(0)
    out = io.BytesIO()
    with tarfile.open(fileobj=raw, mode='r:') as archive:
        arch.write_image(archive, out)
    return out.getvalue()


class ArchRoot(unittest.TestCase):
    def test_conversion(self):
        members = [('root.x86_64/dev', DIR), ('root.x86_64/proc', DIR),
                   ('root.x86_64/bin', LINK, 'usr'), ('root.x86_64/usr', DIR),
                   ('root.x86_64/usr/a', HARD, 'root.x86_64/usr/b'),
                   ('root.x86_64/usr/b', FILE), ('root.x86_64/usr/c', LINK, '../bin/b')]
        image = synthetic(*members)
        self.assertEqual(image, synthetic(*reversed(members)))
        for name, mode, payload in [(b'bin', 0o120755, b'usr'), (b'usr', 0o40755, b''),
                                    (b'usr/a', 0o100755, b'a\0b'), (b'usr/b', 0o100755, b'a\0b'),
                                    (b'usr/c', 0o120755, b'../bin/b'), (b'TRAILER!!!', 0, b'')]:
            self.assertEqual(image[:6], b'070701')
            self.assertEqual(int(image[14:22], 16), mode)
            self.assertEqual(int(image[38:46], 16), 1)
            self.assertEqual(int(image[54:62], 16), len(payload))
            self.assertEqual(int(image[94:102], 16), len(name) + 1)
            self.assertEqual(image[110:111 + len(name)], name + b'\0')
            start = (114 + len(name)) & ~3
            self.assertEqual(image[start:start + len(payload)], payload)
            image = image[(start + len(payload) + 3) & ~3:]
        self.assertFalse(image)

    def test_reject(self):
        x = 'root.x86_64/x'
        for members in [[(x, FILE), (x, FILE)], [(x, DIR), (x, DIR)],
                        [(x, LINK, '/usr'), (x + '/child', FILE)],
                        [(x, LINK, '../outside')], [(x, LINK, '/../../outside')],
                        [(x, HARD, x)], [(x, HARD, '/etc/passwd')],
                        [(x, HARD, x + 'y'), (x + 'y', LINK, 'z')],
                        [(x, tarfile.FIFOTYPE)], [(x, tarfile.CHRTYPE)],
                        [('version', FILE)], [('root.x86_64/dev', FILE)],
                        [('root.x86_64/proc/mem', FILE)], [('root.x86_64//x', FILE)],
                        [('root.x86_64/../x', FILE)], [('/root.x86_64/x', FILE)],
                        [('root.x86_64/TRAILER!!!', FILE)], [('other', FILE)]]:
            with self.subTest(members=members), self.assertRaises(ValueError):
                synthetic(*members)
        with patch.object(arch, 'LIMIT', 128), self.assertRaises(ValueError):
            synthetic((x, FILE))

    def test_integrity(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, image = Path(tmp) / 'input', Path(tmp) / 'image'
            source.write_bytes(b'bad')
            with self.assertRaisesRegex(ValueError, 'size'):
                arch.convert(source, image)
            with patch.object(arch, 'SIZE', 3), self.assertRaisesRegex(ValueError, 'SHA256'):
                arch.convert(source, image)
            self.assertFalse(image.exists())

    @unittest.skipUnless(os.getenv('ARCH_BOOTSTRAP'), 'supply official ARCH_BOOTSTRAP tar.zst')
    def test_release(self):
        with tempfile.TemporaryDirectory() as tmp:
            image = Path(tmp) / 'arch.cpio'
            self.assertEqual(arch.convert(Path(os.environ['ARCH_BOOTSTRAP']), image),
                             (33413, 570171572))
            with image.open('rb') as stream:
                self.assertEqual(hashlib.file_digest(stream, 'sha256').hexdigest(),
                                 '38950ce4b701049a8ef04db06e377b150d73fd8c6ffd25acc18daa10d214c2fa')


if __name__ == '__main__':
    unittest.main()
