"""Inert synthetic media only."""
from hashlib import sha256
from pathlib import Path
from struct import unpack_from
from uuid import UUID
from zlib import crc32
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import boot_volume as b
else:
    import boot_volume as b


class WritableControl(unittest.TestCase):
    fsid = '12345678-1234-1234-1234-abcdef123456'

    def entry_files(self, **kwargs):
        files = {}

        def mtools(home, command, *args, data=None):
            if command == 'mcopy':
                files[args[-1]] = data
            elif command == 'mtype':
                return files[args[-1]]
            else:
                self.assertIn(command, ('mformat', 'mmd'))

        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            loader = d / 'loader.stub'
            loader.write_bytes(b'inert')
            (d / 'nvme.raw').write_bytes(bytes(1 << 20) + b'end')
            with (patch.object(b, '_BOOT', loader),
                  patch.object(b, '_DIGEST', sha256(b'inert').hexdigest()),
                  patch.object(b, '_layout', return_value=(0, 2048, (1 << 20) + 3, b'', b'end')),
                  patch.object(b, 'run', side_effect=mtools)):
                b.populate_root(d, b'kernel', fsid=self.fsid, **kwargs)
        return files

    def test_one_byte(self):
        expected = self.entry_files()
        name = '::/loader/entries/arch.conf'
        self.assertEqual(expected[name], (
            'title Arch Linux\nlinux /vmlinuz-linux\n'
            f'options root=UUID={self.fsid} ro rootflags=subvol=@ rootwait=5 '
            'console=ttyS0,115200 loglevel=7 panic=1 noapic '
            'systemd.log_target=console systemd.log_color=0\n').encode('ascii'))
        expected[name] = expected[name].replace(b' ro ', b' rw ', 1)
        self.assertEqual(self.entry_files(reject_rw=True), expected)
        self.assertEqual(b.root_options(), b.ROOT_OPTIONS)

    def test_invalid(self):
        for key in (None, str(UUID(int=0)), self.fsid.upper(), self.fsid + ' rw', 1):
            with self.assertRaises(ValueError):
                b.root_options(key, reject_rw=True)
        for flag in (0, 1, None, 'rw'):
            with self.assertRaises(ValueError):
                b.populate_root(None, b'kernel', fsid=self.fsid, reject_rw=flag)
        with self.assertRaises(TypeError):
            b.populate(None, b'kernel', b'initrd', reject_rw=True)
        with self.assertRaises(ValueError):
            b._populate(None, b'kernel', b'initrd', fsid=self.fsid, reject_rw=True)
        for mode in ('xro', 'ro ro', 'rw ro', 'ro\t'):
            with patch.object(b, 'ROOT_OPTIONS', b.ROOT_OPTIONS.replace(' ro ', f' {mode} ')):
                with self.assertRaises(ValueError):
                    b.root_options(self.fsid, reject_rw=True)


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

    def direct_disk(self):
        self.disk.unlink()
        self.assertEqual(b._gpt(self.disk, direct=True), (2048, 2097152))
        self.assertLess(self.disk.stat().st_blocks * 512, 16 << 20)

    def test_geometry(self):
        with self.assertRaisesRegex(ValueError, 'GPT'):
            b.populate_root(self.d, b'x')
        self.direct_disk()
        with self.assertRaises(FileExistsError):
            b._gpt(self.disk, direct=True)
        n = 8001573552
        self.assertEqual(self.disk.stat().st_size, n * 512)
        with self.disk.open('r+b') as f:
            self.assertEqual(unpack_from('<B3xII', f.read(512), 450), (238, 1, 0xffffffff))
            tables = []
            for here, twin, start in ((1, n-1, 2), (n-1, 1, n-33)):
                f.seek(here * 512)
                h = f.read(92)
                self.assertEqual(h[:8], b'EFI PART')
                self.assertEqual(unpack_from('<I', h, 16)[0], crc32(h[:16] + bytes(4) + h[20:]))
                self.assertEqual(unpack_from('<4Q', h, 24), (here, twin, 34, n-34))
                f.seek(start * 512)
                t = f.read(16384)
                tables.append(t)
                self.assertEqual(unpack_from('<QIII', h, 72), (start, 128, 128, crc32(t)))
                self.assertEqual(len({h[56:72], t[16:32], t[144:160]}), 3)
            self.assertEqual(*tables)
            self.assertEqual(unpack_from('<QQ', t, 32), (2048, 2099199))
            self.assertEqual(unpack_from('<QQ', t, 160), (2099200, 2099200 + 7999474319 - 1))
            self.assertEqual(UUID(bytes_le=t[128:144]), UUID('0fc63daf-8483-4772-8e79-3d69d8477de4'))
            self.assertIn(f'PARTUUID={UUID(bytes_le=t[144:160])} ', b.ROOT_OPTIONS)
            f.seek(2099200 * 512 - 1)
            f.write(b'!')
        with self.assertRaisesRegex(ValueError, 'stale ESP'):
            b.populate_root(self.d, b'x')

    def test_root(self):
        self.direct_disk()
        with self.disk.open('r+b') as f:
            f.seek(2099200 * 512)
            f.write(b'root marker')
        kernel = b'inert\x00kernel'
        b.populate_root(self.d, kernel)
        self.assertLess(self.disk.stat().st_blocks * 512, 64 << 20)
        with self.disk.open('rb') as f:
            f.seek(2099200 * 512)
            self.assertEqual(f.read(11), b'root marker')
        image = ('-i', 'nvme.raw@@1048576')
        self.assertCountEqual(b.run(self.d, 'mdir', '-a', '-b', '-s', *image, '::/').splitlines(), [
            b'::/EFI/', b'::/EFI/BOOT/', b'::/EFI/BOOT/BOOTX64.EFI', b'::/loader/',
            b'::/loader/entries/', b'::/loader/entries/arch.conf', b'::/loader/loader.conf',
            b'::/vmlinuz-linux'])
        self.assertEqual(b.run(self.d, 'mtype', *image, '::/vmlinuz-linux'), kernel)
        self.assertEqual(b.run(self.d, 'mtype', *image, '::/loader/entries/arch.conf'),
                         b'title Arch Linux\nlinux /vmlinuz-linux\n'
                         b'options root=PARTUUID=587e3ae9-3423-4db2-ab6c-12015391a569 '
                         b'rootfstype=btrfs ro rootflags=subvol=@ rootwait=5 '
                         b'console=ttyS0,115200 loglevel=7 panic=1 noapic '
                         b'systemd.log_target=console systemd.log_color=0\n')
        with self.assertRaisesRegex(ValueError, 'stale ESP'):
            b.populate_root(self.d, kernel)

    def test_payload_controls(self):
        with self.assertRaises(TypeError):
            b.populate(self.d, b'a')
        for bad in (None, 'a', bytearray(b'a'), b'', bytes((90 << 20) + 1)):
            with self.assertRaisesRegex(ValueError, 'invalid boot payloads'):
                b.populate_root(self.d, bad)
            with self.assertRaisesRegex(ValueError, 'invalid boot payloads'):
                b.populate(self.d, b'a', bad)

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
