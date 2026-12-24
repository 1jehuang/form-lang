"""Inert synthetic media only."""
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import boot_volume as b
else:
    import boot_volume as b


class Volume(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.disk = self.d / 'nvme.raw'
        self.assertEqual(b._gpt(self.disk), (2048, 196608))

    def test_substitution(self):
        for i in range(2):
            d = self.d if not i else self.d / 'second'
            if i:
                d.mkdir()
                b._gpt(d / 'nvme.raw')
            kernel = bytes([i]) + bytes(range(256))
            b.populate(d, kernel, b'init\x00rd')

            def read(name):
                return b.run(d, 'mtype', '-i', 'nvme.raw@@1048576', '::/' + name)

            self.assertEqual(read('vmlinuz-linux'), kernel)
            self.assertEqual(read('initramfs-linux.img'), b'init\x00rd')
            self.assertEqual(read('loader/loader.conf'), b'default arch.conf\ntimeout 0\neditor no\n')
            self.assertEqual(read('loader/entries/arch.conf'),
                             b'title Arch Linux\nlinux /vmlinuz-linux\ninitrd /initramfs-linux.img\n'
                             b'options console=ttyS0,115200 loglevel=7 rdinit=/init panic=1 noapic\n')
            self.assertEqual(sha256(read('EFI/BOOT/BOOTX64.EFI')).hexdigest(), b._DIGEST)
            with self.assertRaisesRegex(ValueError, 'stale'):
                b.populate(d, kernel, b'other')

    def test_targets(self):
        with self.assertRaises(FileExistsError):
            b._gpt(self.disk)
        alias = self.d / 'alias'
        alias.symlink_to(self.d)
        with self.assertRaises(ValueError):
            b.populate(alias, b'a', b'b')
        other = self.disk.rename(self.d / 'other')
        self.disk.symlink_to(other)
        with self.assertRaises(ValueError):
            b.populate(self.d, b'a', b'b')
        self.disk.unlink()
        self.disk.hardlink_to(other)
        with self.assertRaises(ValueError):
            b.populate(self.d, b'a', b'b')

    def test_malformed(self):
        for bad in ('a', b'', bytes(90 << 20)):
            with self.assertRaises(ValueError):
                b.populate(self.d, bad, b'b')
        for offset in (512, 1024, -512, -1024, 97 * 2**20 - 1):
            with self.disk.open('r+b') as f:
                f.seek(offset, 2 if offset < 0 else 0)
                pos = f.tell()
                old = f.read(1)
                f.seek(pos)
                f.write(b'!')
                f.flush()
                with self.assertRaises(ValueError):
                    b.populate(self.d, b'a', b'b')
                f.seek(pos)
                f.write(old)
        with self.disk.open('wb'):
            pass
        with self.assertRaises(ValueError):
            b.populate(self.d, b'a', b'b')

    def test_readback(self):
        with patch.object(b, 'run', return_value=b'wrong'):
            with self.assertRaisesRegex(ValueError, 'readback'):
                b.populate(self.d, b'a', b'b')


if __name__ == '__main__':
    unittest.main()
