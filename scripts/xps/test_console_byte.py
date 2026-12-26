"""In-memory serial transcript and keyboard protocol checks."""
import io
import unittest
from unittest.mock import Mock, call, patch

if __package__:
    from . import console_byte, scanout
else:
    import console_byte
    import scanout

ROWS = [b'FORM TTY BYTE MODE', b'FORM TTY BYTES abyz', b'FORM TTY ARMED',
        b'FORM TTY LINE efGh', b'FORM CONTROL DONE']


def events(sequence):
    return [{'type': 'key', 'data': {'down': item[0] == '+',
            'key': {'type': 'qcode', 'data': item[1:]}}} for item in sequence.split()]


# Ctrl-D, Ctrl-U, DEL. No Return until the visible editor.
RAW = events('+a -a +b -b +ctrl +d -d +u -u -ctrl +backspace -backspace +y -y +z -z')
LINE = events('+e -e +f -f +x -x +backspace -backspace +shift +g -g -shift +h -h +ret -ret')


def frame(rows):
    return b'\n'.join(rows) + b'\n'


class ByteTest(unittest.TestCase):
    def setUp(self):
        self.prompt = object.__new__(console_byte.Prompt)
        self.prompt._letters = 'efgh'
        self.prompt._key = 'abyz'

    def test_token(self):
        for key in ('aby', 'abyzz', 'abyz\n', 'abxz', 'abYz', 'ab1z', 'aayz',
                    'abgz', b'abyz', type('Derived', (str,), {})('abyz')):
            self.prompt._key = key
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.prompt.initial()

    def test_receipt(self):
        for sep in (b'\n', b'\r\n'):
            self.assertEqual(self.prompt.receipt(sep.join([b'boot', *ROWS, b''])), 'efGh')
        for i, row in enumerate(ROWS):
            before, after = ROWS[:i], ROWS[i+1:]
            for replacement in ([], [row, row], [b'log: ' + row, row], [row + b'\r\r'],
                                [row[:-1] + b'q'], [row + b'\0']):
                with self.subTest(i=i, replacement=replacement), self.assertRaises(ValueError):
                    self.prompt.receipt(frame(before + replacement + after))
            if i:
                with self.subTest(swap=i), self.assertRaises(ValueError):
                    self.prompt.receipt(frame(before[:-1] + [row, before[-1]] + after))

    def trigger(self, snapshots, replies):
        serial = Mock()
        serial.name = 'serial'
        serial.exists.return_value = True
        serial.open.side_effect = [io.BytesIO(frame(rows)) for rows in snapshots]
        self.monitor = Mock()
        self.monitor.command.side_effect = replies
        self.monitor.process.poll.side_effect = [None] * (len(snapshots) - 1) + [1]
        self.monitor.remaining.return_value = 1
        with patch.object(scanout, 'time'):
            return scanout._trigger(self.monitor, serial, self.prompt)

    def test_two_phases(self):
        self.assertEqual(self.trigger([ROWS[:i] for i in range(1, 6)], [{}, {}]), 'efGh')
        self.assertEqual(self.monitor.command.call_args_list, [
            call('input-send-event', events=RAW), call('input-send-event', events=LINE)])

    def test_early_prompt(self):
        for rows in ([ROWS[2]], ROWS[:3]):
            with self.assertRaisesRegex(ValueError, 'line prompt before byte'):
                self.trigger([rows], [])
            self.monitor.command.assert_not_called()

    def test_bad_replies(self):
        for bad in (None, [], {'error': 'failed'}):
            with self.assertRaisesRegex(ValueError, 'byte injection reply'):
                self.trigger([ROWS[:1]], [bad])
            with self.assertRaisesRegex(ValueError, 'terminal injection reply'):
                self.trigger([ROWS[:1], ROWS[:3]], [{}, bad])


if __name__ == '__main__':
    unittest.main()
