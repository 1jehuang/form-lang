"""Offline Readline serial and keyboard protocol tests."""
import io
import unittest
from itertools import permutations
from unittest.mock import Mock, call, patch

if __package__:
    from . import console_edit, scanout
else:
    import console_edit
    import scanout

ROWS = (b'FORM TTY ARMED', b'FORM TTY EDIT wyAz', b'FORM TTY RESTORED',
        b'FORM CONTROL DONE')


def frame(rows):
    return b'\n'.join((*rows, b''))


def request(pair):
    events = [dict(type='key', data=dict(down=k.startswith('+'),
                   key=dict(type='qcode', data=k[1:]))) for k in pair.split()]
    return call.command('input-send-event', events=events)


# Shift spans two requests.
REQUESTS = [request(pair) for pair in (
    '+w -w', '+z -z', '+left -left', '+x -x', '+y -y', '+left -left',
    '+left -left', '+delete -delete', '+right -right', '+shift +a',
    '-a -shift', '+ret -ret')]


class EditTest(unittest.TestCase):
    def setUp(self):
        with patch.object(console_edit.console_line.secrets, 'SystemRandom') as rng:
            sample = rng.return_value.sample
            sample.return_value = list('wyaz')
            self.prompt = console_edit.Prompt()
            sample.assert_called_once_with('abcdefghijklmnopqrstuvwyz', 4)

    def test_challenge(self):
        self.assertEqual(self.prompt.answer, 'wyAz')
        self.prompt._letters = 'efgh'
        self.assertEqual(self.prompt.answer, 'efGh')
        self.assertEqual(self.prompt.receipt(frame(ROWS).replace(b'wyAz', b'efGh')), 'efGh')
        with self.assertRaises(ValueError):
            self.prompt.receipt(frame(ROWS))
        for bad in ('abc', 'abcde', 'abcd\n', 'abxd', 'abAd', 'abc1', 'abca',
                    b'abcd', type('Derived', (str,), {})('abcd')):
            self.prompt._letters = bad
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.prompt.events()

    def test_receipt(self):
        for sep in (b'\n', b'\r\n'):
            self.assertEqual(self.prompt.receipt(sep.join((b'boot', *ROWS, b''))), 'wyAz')
        for order in permutations(ROWS):
            if order != ROWS:
                with self.subTest(order=order), self.assertRaises(ValueError):
                    self.prompt.receipt(frame(order))
        for i, row in enumerate(ROWS):
            for change in ((), (row, row), (row + b'\0',), (row + b'\r\r',),
                           (row[:-1] + b'q',), (b'log: ' + row, row)):
                with self.subTest(i=i, change=change), self.assertRaises(ValueError):
                    self.prompt.receipt(frame(ROWS[:i] + change + ROWS[i+1:]))

    def trigger(self, snapshots, replies, remaining=1, name='serial'):
        serial = Mock()
        serial.name = name
        serial.exists.return_value = True
        serial.open.side_effect = [io.BytesIO(data) for data in snapshots]
        monitor = Mock()
        monitor.command.side_effect = replies
        monitor.remaining.return_value = remaining
        monitor.process.poll.side_effect = [None] * (len(snapshots) - 1) + [1]
        self.trace = Mock()
        self.trace.attach_mock(monitor.command, 'command')
        with patch.object(scanout, 'time') as clock:
            self.trace.attach_mock(clock.sleep, 'sleep')
            return scanout._trigger(monitor, serial, self.prompt)

    def test_paced_edit_once_after_arm(self):
        snapshots = [ROWS[0][:-1], frame(ROWS[:1]), frame(ROWS[:3]), frame(ROWS)]
        for name, budget in (('serial', 1), ('wire', 0.01)):
            with self.subTest(name=name):
                result = self.trigger(snapshots, [{}] * 12, budget, name)
                self.assertEqual(result, 'wyAz')
                poll = call.sleep(min(budget, 0.02))
                expected = [poll, REQUESTS[0]]
                for pair in REQUESTS[1:]:
                    expected.extend([call.sleep(min(budget, 0.05)), pair])
                self.assertEqual(self.trace.mock_calls, expected + [poll, poll])

    def test_wait_for_line_ending(self):
        for bad in (ROWS[0], ROWS[0] + b'!\n', b'bad-' + frame(ROWS[:1])):
            with self.subTest(bad=bad), self.assertRaisesRegex(RuntimeError, 'guest exited'):
                self.trigger([bad], [])
            self.trace.command.assert_not_called()
        with self.assertRaises(ValueError):
            self.prompt.receipt(frame(ROWS)[:-1])

    def test_done_before_injection(self):
        for rows in (ROWS[-1:], ROWS):
            self.assertEqual(self.trigger([frame(rows)], []), 0)
            self.trace.command.assert_not_called()

    def test_refusal_stops_edit(self):
        for i in range(12):
            for bad in (None, [], {'error': 'failed'}):
                with self.subTest(i=i, bad=bad):
                    with self.assertRaisesRegex(ValueError, 'edit injection reply'):
                        self.trigger([frame(ROWS[:1])], [{}] * i + [bad])
                    self.assertEqual(self.trace.mock_calls[::2], REQUESTS[:i+1])
                    self.assertEqual(len(self.trace.mock_calls), 2*i + 1)


if __name__ == '__main__':
    unittest.main()
