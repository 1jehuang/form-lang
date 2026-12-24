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
            self.assertEqual([], list(root.iterdir()))
        for marker in (os.uname().release.encode(), b'efi: EFI v', b'/NVMe(',
                       b'initrd=\\initramfs-linux.img', control._CMDLINE.encode(), b'GUEST-OK', control._DONE):
            for output in (plain, zipped):
                self.assertIn(marker, output)


if __name__ == '__main__':
    unittest.main()
