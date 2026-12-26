"""No device access. Exercise the one-shot keyboard protocol and both measurement gates."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import compare, console_line as line, scanout
else:
    import compare
    import console_line as line
    import scanout


class Terminal(unittest.TestCase):
    def setUp(self):
        self.keys = line.Prompt()
        self.keys._letters = 'fdus'
        self.data = b'FORM TTY ARMED\r\nFORM TTY LINE fdUs\nFORM CONTROL DONE\n'

    def test_protocol(self):
        self.assertEqual('fdUs', self.keys.receipt(self.data))
        events = self.keys.events()
        self.assertTrue(all(x['type'] == 'key' and x['data']['key']['type'] == 'qcode'
                            for x in events))
        self.assertEqual([(x['data']['key']['data'], x['data']['down']) for x in events],
                         [('f', True), ('f', False), ('d', True), ('d', False),
                          ('x', True), ('x', False), ('backspace', True), ('backspace', False),
                          ('shift', True), ('u', True), ('u', False), ('shift', False),
                          ('s', True), ('s', False), ('ret', True), ('ret', False)])
        for letters in ('a', 'bbbb', 'fdxs', 'fdUs', 'fd-s', 'abcd\n', 7):
            self.keys._letters = letters
            with self.assertRaises(ValueError):
                self.keys.events()

    def test_reject(self):
        for data in (self.data + self.data, self.data.split(b'\n', 1)[1], self.data[:-3],
                     self.data.replace(b'fdUs', b'fdus'), self.data.replace(b'fdUs', b'fdxUs'),
                     self.data + b'FORM TTY ARMED\n', self.data.replace(b'LINE', b'LOST')):
            with self.assertRaises(ValueError):
                self.keys.receipt(data)

    def test_trigger(self):
        # Fragments and repeated arm markers may not inject a second line.
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / 'wire'
            p.write_bytes(b'FORM TTY AR')
            monitor = Mock()
            monitor.process.poll.return_value = None
            monitor.command.return_value = {}
            monitor.remaining.return_value = 5.0
            fragments = iter((b'MED\n', b'FORM TTY ARMED\n', b'FORM CONTROL DONE\n'))

            def more(_):
                with p.open('ab') as stream:
                    stream.write(next(fragments))

            with patch.object(scanout.time, 'sleep', more):
                self.assertEqual('fdUs', scanout._trigger(monitor, p, self.keys))
            monitor.command.assert_called_once_with('input-send-event', events=self.keys.events())
            p.write_bytes(b'FORM CONTROL DONE\n')
            self.assertEqual(0, scanout._trigger(monitor, p, self.keys))
            monitor.command.assert_called_once()

    def test_pair(self):
        bar = 0xc0000000
        screen = dict(width=1280, height=800, bar=bar, injected='fdUs')
        measured = dict(screen, pixels=256000, text_sha256='f' * 64)
        log = b'Form Kernel: x86_64\nForm Kernel: tick limit\n'
        files = {'/etc/form-control.sh': b'other'}
        with (patch.object(compare, 'carrier', return_value=(b'carrier', b'archive')) as carrier,
              patch.object(line, 'Prompt', return_value=self.keys),
              patch.object(compare.linux_control, 'boot_display', return_value=(self.data, screen)) as linux,
              patch.object(compare.efi_guest, 'boot_display') as guest):
            def check(status=124, out=self.data, logs=log, **attrs):
                guest.return_value = status, out, b'', logs, {**measured, **attrs}
                return compare.check_terminal('work', 'kernel', 'efi', 'flat', files)[1]

            self.assertEqual([], check())
            carrier.assert_called_once_with('terminal', {'/etc/form-control.sh': line.COMMAND}, 'work')
            self.assertEqual(files['/etc/form-control.sh'], b'other')
            self.assertEqual(guest.call_args.kwargs, linux.call_args.kwargs)
            self.assertTrue(check(0))
            self.assertTrue(check(out=self.data[:-6]))
            self.assertTrue(check(logs=b''))
            for attr in (dict(pixels=255999), dict(width=640), dict(bar=0x80000000),
                         dict(injected='abcd'), dict(text_sha256='')):
                self.assertTrue(check(**attr))
            linux.return_value = self.data, dict(screen, injected='aaaa')
            with self.assertRaises(RuntimeError):
                check()


if __name__ == '__main__':
    unittest.main()
