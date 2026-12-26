"""Offline only: synthetic streams and an in-memory ESP dictionary."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import root_media as root
else:
    import root_media as root

v = root.volume
FS = '587e3ae9-3423-4db2-ab6c-12015391a569'
INIT = b'070701TRAILER!!!' + bytes(4)
D = Path('inert')


class Media(unittest.TestCase):
    def entry(self, fn, direct, archive, options, **kwargs):
        files = {}
        reads = []

        def run(home, op, *args, data=None):
            if op == 'mcopy':
                files[args[-1]] = data
            elif op == 'mtype':
                reads.append(args[-1])
                return files[args[-1]]

        with patch.object(v, '_directory', side_effect=lambda p: p), \
                patch.object(v, '_layout') as layout, \
                patch.object(v, '_regular'), \
                patch.object(v, '_DIGEST', sha256(b'L').hexdigest()), \
                patch.object(Path, 'mkdir'), patch.object(v, 'run', run):
            args = () if archive is None else (archive,)
            # Zero ESP between the synthetic headers.
            disk = BytesIO(bytes(512 + (1 << 20)) + b'x')
            layout.return_value = (1, 2048, len(disk.getbuffer()), b'', b'x')
            v._regular.side_effect = [disk, BytesIO(b'L')]
            fn(D, b'K', *args, **kwargs)
            layout.assert_called_once_with(direct=direct)
        self.assertEqual(reads, list(files))
        self.assertEqual(files['::/vmlinuz-linux'], b'K')
        self.assertEqual(files.get('::/initramfs-linux.img'), archive)
        text = 'title Arch Linux\nlinux /vmlinuz-linux\n'
        if archive:
            text += 'initrd /initramfs-linux.img\n'
        self.assertEqual(files['::/loader/entries/arch.conf'],
                         (text + 'options ' + options + '\n').encode())

    def test_entries(self):
        self.entry(v.populate_root, True, None, v.ROOT_OPTIONS)
        for fs in (None, FS):
            self.entry(v.populate_linux_nvme, True, INIT, v.root_options(fs), fsid=fs)
        ro = v.root_options(FS)
        self.entry(v.populate_root, True, None, ro.replace(' ro ', ' rw '), fsid=FS, reject_rw=True)
        self.assertEqual(sum(a != b for a, b in zip(ro, v.root_options(FS, reject_rw=True))), 1)
        self.entry(v.populate, False, b'I', v.CMDLINE)
        self.entry(v.populate, False, b'I', v.DISPLAY_CMDLINE, display=True)

    @patch.object(v, '_directory', side_effect=AssertionError)
    def test_refusals(self, unused):
        for bad in (None, b'', bytearray(INIT), INIT[1:], INIT + b'x', INIT + b'junk',
                    b'070702' + INIT[6:], INIT.ljust((64 << 20) + 4, b'\0')):
            self.assertRaises(ValueError, v.populate_linux_nvme, D, b'K', bad)
        for k in (b'', bytearray(b'K'), bytes(90 << 20)):
            self.assertRaises(ValueError, v.populate_linux_nvme, D, k, INIT)
        for kw in (dict(display=True), dict(reject_rw=True), dict(fsid=FS.upper())):
            self.assertRaises(ValueError, v._populate, D, b'K', INIT, linux_nvme=True, **kw)
        self.assertRaises(ValueError, root.media, D, None, b'K', linux_initrd=INIT, reject_rw=True)

    def test_copy(self):
        part = Mock(name='partition')
        part.name = 'root.btrfs'
        part.lstat.return_value.st_size = 4
        tree = root.SystemTree(part, sha256(b'data').hexdigest(), b'not boot', length=4)
        with patch.object(v, 'ROOT_BYTES', 4), patch.object(v, '_directory'), \
                patch.object(v, '_gpt', return_value=(1, 2)) as gpt, \
                patch.object(v, '_regular', side_effect=[BytesIO(), BytesIO(b'data'),
                                                        BytesIO(), BytesIO(b'fail')]), \
                patch.object(v, 'populate_linux_nvme') as populate, patch.object(v, 'populate_root'):
            tree.populate_linux_nvme(D, b'K', INIT)
            gpt.assert_called_once_with(D / 'nvme.raw', direct=True)
            populate.assert_called_once_with(D, b'K', INIT, fsid=None)
            with self.assertRaisesRegex(ValueError, 'different root'):
                tree.populate_linux_nvme(D, b'K', INIT)
            self.assertRaises(ValueError, tree.populate_linux_nvme, D, b'K', None)


if __name__ == '__main__':
    unittest.main()
