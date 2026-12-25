import os
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import linux_control as control
else:
    import linux_control as control


class LinuxControl(unittest.TestCase):
    def test_archive(self):
        files = {'/init': b'x', '/a/b': b'y'}
        self.assertEqual(control.newc(files), control.newc(dict(reversed(files.items()))))
        self.assertEqual(control.newc(files), control.newc({**files, '/a': None}))
        empty = control.newc({'/empty': None})
        self.assertIn(b'empty\0', empty)
        self.assertNotIn(b'.keep', empty)
        for bad in ({'/dev/null': None}, {'/a': b'', '/a/b': None}, {'/a': False}):
            with self.assertRaises(ValueError):
                control.newc(bad)
        for path in ('/', 'init', '/a//b', '/a/../b', '/dev', '/dev/null/x',
                     '/dev/console', '/TRAILER!!!', '/a', '/x\0', '/' + 'x' * 256):
            with self.assertRaises(ValueError):
                control.newc({**files, path: b''})
        with self.assertRaises(ValueError):
            control.boot(Path('other'), control.newc(files), Path('.'))
        with self.assertRaises(ValueError):
            control.boot(control._KERNEL, b'junk', Path('.'))

    def _records(self, archive):
        pos = 0
        records = {}
        while True:
            header = archive[pos:pos + 110]
            self.assertRegex(header, rb'\A070701[0-9a-f]{104}\Z')
            fields = [int(header[i:i + 8], 16) for i in range(6, 110, 8)]
            pos += 110
            chunks = []
            for size in (fields[11], fields[6]):
                chunks.append(archive[pos:pos + size])
                self.assertEqual(len(chunks[-1]), size)
                pos += size
                pad = -pos % 4
                self.assertEqual(archive[pos:pos + pad], bytes(pad))
                pos += pad
            name, data = chunks
            self.assertTrue(name.endswith(b'\0'))
            self.assertNotIn(b'\0', name[:-1])
            key = name[:-1].decode('ascii')
            if key == 'TRAILER!!!':
                self.assertEqual(data, b'')
                self.assertEqual(archive[pos:], bytes(-pos % 512))
                return records
            self.assertNotIn(key, records, 'duplicate archive name')
            records[key] = fields[1], fields[4], data

    def test_link_archive(self):
        targets = {'/init': 'sbin/start', '/sbin/start': '/real', '/x': '!',
                   '/long': 'a' * 4095, '/bin/sh': '../usr/bin/sh'}
        files = {path: control.Link(target) for path, target in targets.items()}
        archive = control.newc({**files, '/real': b'#!/bin/sh\n'})
        records = self._records(archive)
        for path, target in targets.items():
            self.assertEqual(records[path[1:]], (0o120777, 1, target.encode('ascii')))
        self.assertEqual(records['real'], (0o100755, 1, b'#!/bin/sh\n'))
        self.assertEqual(records['dev/console'], (0o20600, 1, b''))
        self.assertEqual(records['sbin'], (0o40755, 2, b''))
        with self.assertRaisesRegex(AssertionError, 'duplicate archive name'):
            self._records(archive.replace(b'sbin\0', b'init\0', 1))

    def test_invalid_links(self):
        for target in ('', 'a' * 4096, 'a\0b', '\n', '\x7f', 'é', b'x', None):
            with self.subTest(target=target), self.assertRaises(ValueError):
                control.newc({'/init': control.Link(target)})
        link = control.Link('/real')
        for bad in ({'/a': link, '/a/b': None}, {'/a/b': link, '/a': link},
                    {'/a': link, '/a/b/c': b''}, {'/dev/console': link},
                    {'/a': link, '/./a': link}, {'//a': link}, {'/a/': link}):
            with self.assertRaises(ValueError):
                control.newc(bad)

    def test_early(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            late = control.newc({'/init': b'fixture'})
            raw, cut = control._early()
            self.assertTrue(self._records(raw).keys() >= {'kernel/form/early', 'early_cpio'})
            mixed, expanded = control.early_frame(root, late)
            self.assertEqual(mixed, raw + control.zstd(root, late))
            self.assertEqual(expanded, raw[:cut] + late)
            self.assertIn(b'TRAILER!!!\0\x28\xb5\x2f\xfd', raw[:cut])
            self.assertTrue(control._paired(root, mixed, expanded))
            for carrier, out in ((mixed[:-1], expanded), (mixed, late),
                                 (raw[:cut] + mixed[len(raw):], expanded),
                                 (mixed, b'X' + expanded[1:])):
                with self.assertRaisesRegex(ValueError, 'different compressed'):
                    control.boot(control._KERNEL, carrier, root, expanded=out)

    def test_serial_failure(self):
        for reason, data in [('timeout', b''), ('EOF', b'incomplete'), ('EOF', control._DONE),
                             ('EOF', b'About to execute: echo ' + control._DONE + b'\n'),
                             ('panic', b'Kernel panic\n' + control._DONE + b'\n')]:
            r, w = os.pipe()
            with os.fdopen(r, 'rb') as stream, os.fdopen(w, 'wb') as writer:
                if data:
                    writer.write(data)
                    writer.close()
                with self.assertRaisesRegex(RuntimeError, reason):
                    control._serial(stream, 0.1)

    def test_guest(self):
        files = {'/init': b'#!/bin/sh\necho GUEST-OK\necho FORM CONTROL DONE\nwhile :; do :; done\n'}
        for path in ('/bin/sh', '/lib64/ld-linux-x86-64.so.2', '/usr/lib/libreadline.so.8',
                     '/usr/lib/libc.so.6', '/usr/lib/libncursesw.so.6'):
            files[path] = Path(path).read_bytes()
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            raw = control.newc(files)
            compressed = control.zstd(root, raw)
            self.assertLess(len(compressed), len(raw))
            with self.assertRaisesRegex(ValueError, 'different compressed'):
                control.boot(control._KERNEL, compressed[:-1], root, expanded=raw)
            plain = control.boot(control._KERNEL, raw, root)
            zipped = control.boot(control._KERNEL, compressed, root, expanded=raw)
            mixed, expanded = control.early_frame(root, raw)
            joined = control.boot(control._KERNEL, mixed, root, expanded=expanded)
            self.assertEqual([], list(root.iterdir()))
        for marker in (os.uname().release.encode(), b'efi: EFI v', b'/NVMe(',
                       b'initrd=\\initramfs-linux.img', control._CMDLINE.encode(), b'GUEST-OK', control._DONE):
            for output in (plain, zipped, joined):
                self.assertIn(marker, output)


if __name__ == '__main__':
    unittest.main()
