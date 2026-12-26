"""Offline serial and output admission controls. Never build or boot media."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import paged_linux as paged
else:
    import paged_linux as paged


DONE = b'FORM CONTROL DONE\n'
MARK = b'FORM PAGED\n'


class PagedLinux(unittest.TestCase):
    def test_fills(self):
        for second, ident, other in ((False, b'a', b'b'), (True, b'b', b'a')):
            line = b'PAGES /mnt/fill-' + ident + b' 138412032 270336\n'
            good = line + DONE
            paged._filled(good, second)
            paged._filled(b'boot\r\n' + good.replace(b'\n', b'\r\n'), second)
            for bad in (DONE, line, good[:-1], good + b'x', b'x' + good, line + good,
                        DONE + good, b'PAGES stale\n' + good, good.replace(b'-' + ident, b'-' + other),
                        good.replace(b'138412032', b'138412031'), good.replace(b'270336', b'270335')):
                with self.subTest(second=second, bad=bad), self.assertRaises(ValueError):
                    paged._filled(bad, second)

    def test_checksums(self):
        files = {'/episode': b'first\0', '/late': b'challenge'}
        a, b = (sha256(v).hexdigest().encode() + b'  ' + k.encode() + b'\n' for k, v in files.items())
        good = MARK + a + b + DONE
        paged.receipt(good, files)
        paged.receipt(b'boot\r\n' + good.replace(b'\n', b'\r\n'), files)
        # A clocksource report can precede the transaction, never split it.
        noise = b'[    4.0] clocksource: Switched to clocksource tsc\r\n'
        paged.receipt(noise + good, files)
        for split in (MARK, MARK + a, MARK + a + b):
            with self.assertRaises(ValueError):
                paged.receipt(split + noise + good[len(split):], files)
        for name, row in zip(files, (a, b)):
            changed = {**files, name: files[name] + b'!'}
            with self.subTest(changed=name), self.assertRaises(ValueError):
                paged.receipt(good, changed)
            stale = b'F' * 64 + b'\t*' + name.encode() + b'\r\n'
            for bad in (row + good, stale + good, good.replace(row, b''), good.replace(row, row * 2),
                        good.replace(row, row.replace(b'  ', b' *'))):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    paged.receipt(bad, files)
        for bad in (b'x' + good, MARK + good, DONE + good, b'FORM PAGED stale\n' + good,
                    a + b + DONE, MARK + b + a + DONE, MARK + a + b, good[:-1], good + b'noise'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                paged.receipt(bad, files)

    def test_output_boundary(self):
        with TemporaryDirectory() as tmp, \
                patch.object(paged.arch_userspace, 'sparse_files', side_effect=AssertionError) as files, \
                patch.object(paged.root_media, 'prepare_system', side_effect=AssertionError) as prepare, \
                patch.object(paged.chunk_linux, '_populate', side_effect=AssertionError) as populate:
            parent = Path(tmp).resolve()
            work = parent / 'paged'
            parent.chmod(0o755)
            with self.assertRaises(ValueError):
                paged.create(parent)
            self.assertFalse(work.exists())
            parent.chmod(0o700)
            work.mkdir(mode=0o700)
            media = work / 'root.btrfs'
            media.write_bytes(b'caller')
            for mode in (0o700, 0o755):
                work.chmod(mode)
                with self.assertRaises(FileExistsError):
                    paged.create(parent)
                self.assertEqual(media.read_bytes(), b'caller')
                self.assertEqual(list(work.iterdir()), [media])
            for guard in (files, prepare, populate):
                guard.assert_not_called()


if __name__ == '__main__':
    unittest.main()
