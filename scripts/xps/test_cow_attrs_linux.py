from hashlib import sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_attrs_linux as attrs
else:
    import cow_attrs_linux as attrs

linux = attrs.cow_linux
MARKER = b'a' * 32 + b'\n'
TOKEN = b'b' * 32 + b'\n'


class AttributeReceipt(unittest.TestCase):
    def test_stages(self):
        for edited in (False, True):
            token = TOKEN if not edited else b'c' * 32 + b'\n'
            with patch.object(linux, '_control', return_value=b'archive') as control, \
                    patch.object(linux, '_check_image') as check:
                attrs.verify(None, b'disk', MARKER, token, edited=edited)
            control.assert_called_once_with(attrs._PROBE, ('/usr/bin/getfattr',))
            self.assertNotIn(token, attrs._PROBE)
            rows = check.call_args.args[3]
            check.assert_called_once_with(None, b'disk', b'archive', rows)
            self.assertEqual(rows[-1], b'BTRFS /mnt/report count ' + (b'2' if edited else b'3'))
            out = b'\n'.join([b'Linux version synthetic test',
                              b'found 163840 bytes used, no error found', b'BTRFS CHECK OK',
                              b'BTRFS FILES', *rows, b'BTRFS END', linux.linux_control._DONE])
            for raw, count in [(token, 2), (b'', int(not edited)), (bytes([0, 1, 255, 10]), 1),
                               (MARKER, 1), (b'line\n', 1)]:
                self.assertEqual(out.count(sha256(raw).hexdigest().encode()), count)
            with patch.object(linux.os, 'uname') as uname:
                uname.return_value.release = 'synthetic'
                linux._receipt(out, rows)
                for row in rows + [b'BTRFS CHECK OK', b'BTRFS END']:
                    with self.assertRaises(ValueError):
                        linux._receipt(out.replace(row, row + b'!', 1), rows)
                with self.assertRaises(ValueError):
                    linux._receipt(out.replace(b'BTRFS END', b'/mnt/extra\nBTRFS END'), rows)

    def test_linux_origin(self):
        # No disk bytes or mount path can be supplied by the caller. Only
        # the Linux writer receives the first value, as data, not as code.
        with patch.object(linux, '_control_files', return_value={'/init': attrs._CREATE}) as build, \
                patch.object(linux.linux_control, 'newc', return_value=b'archive') as encode, \
                patch.object(linux, 'initial', return_value=b'empty') as fresh, \
                patch.object(linux, '_check_image', return_value=b'from-linux') as write:
            self.assertEqual(attrs.create(None, MARKER, TOKEN), b'from-linux')
        self.assertIn('/usr/bin/setfattr', build.call_args.args[1])
        self.assertNotIn(TOKEN, attrs._CREATE)
        self.assertTrue(attrs._CREATE.endswith(attrs._REPORT))
        self.assertEqual(encode.call_args.args[0]['/tmp/note'], b'0x' + TOKEN.hex().encode() + b'\n')
        fresh.assert_called_once_with(None, MARKER)
        write.assert_called_once_with(None, b'empty', b'archive', attrs._expected(MARKER, TOKEN, False),
                                      exchange=True)

    def test_no_leaked_disk_marker(self):
        with patch.object(linux, '_control_files', return_value={}), \
                patch.object(linux.linux_control, 'newc', return_value=MARKER), \
                patch.object(linux, 'initial') as fresh, self.assertRaisesRegex(ValueError, 'marker'):
            attrs.create(None, MARKER, TOKEN)
        fresh.assert_not_called()

    def test_capacity(self):
        full = {'marker': MARKER, **{f'f{i:02d}': b'v' for i in range(31)}}
        for files, raw in [({'marker': MARKER}, bytes(range(256)) * 16), (full, TOKEN)]:
            with patch.object(linux, '_control', return_value=b'archive') as control, \
                    patch.object(linux, '_check_image') as check:
                attrs.capacity(None, b'disk', files, raw)
            control.assert_called_once_with(attrs._CAPACITY, ('/usr/bin/getfattr',))
            rows = check.call_args.args[3]
            check.assert_called_once_with(None, b'disk', b'archive', rows)
            self.assertEqual(rows[:2 * len(files)], linux._expected(files))
            self.assertEqual(rows.count(b'BTRFS /mnt count 0'), 1)
            self.assertEqual(sum(row.endswith(b' count 0') for row in rows), len(files))
            self.assertEqual(rows[-1], b'BTRFS /mnt/marker count 8')
            name = 'user.' + 'x' * 250
            self.assertEqual(rows[-2],
                             f'BTRFS /mnt/marker {name} {len(raw)} {sha256(raw).hexdigest()}'.encode())
            for missing in (MARKER, raw):
                with patch.object(linux, '_control', return_value=missing), \
                        patch.object(linux, '_check_image') as check, self.assertRaises(ValueError):
                    attrs.capacity(None, b'disk', files, raw)
                check.assert_not_called()

    def test_mixed_sizes(self):
        for files, value in [({'marker': MARKER}, TOKEN), ({'f': TOKEN}, bytes(4096)),
                             ({'marker': MARKER, 'f': TOKEN}, bytes(4096))]:
            with patch.object(linux, '_control') as control, self.assertRaises(ValueError):
                attrs.capacity(None, b'disk', files, value)
            control.assert_not_called()

    def test_reject_challenge_leaks(self):
        for leak in (MARKER, TOKEN):
            with patch.object(linux, '_control', return_value=leak), \
                    patch.object(linux, '_check_image') as check, self.assertRaises(ValueError):
                attrs.verify(None, b'disk', MARKER, TOKEN, edited=False)
            check.assert_not_called()


if __name__ == '__main__':
    unittest.main()
