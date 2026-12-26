"""Offline station challenge across append boundaries. No guest launch."""
from io import BytesIO
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import test_live_manager as live, test_station as station
    from .test_live_console import HEAD, GOOD, record
else:
    import test_live_manager as live
    import test_station as station
    from test_live_console import HEAD, GOOD, record


ARM = b'FORM TTY ARMED\r\n'
TOKEN = live.KEY.encode() + b' abCd\n'
EDIT = b'FORM TTY EDIT abCd\n'
REST = EDIT + b'FORM TTY RESTORED\nFORM DESK SAVED ' + TOKEN + live.LIVE + live.TAIL
START = HEAD + record(1, live.HEADER + ARM)


class StationFrames(unittest.TestCase):
    def setUp(self):
        self.keys = object.__new__(station.console_edit.Prompt)
        self.keys._letters = 'abcd'

    def replay(self, *chunks, exited=False):
        self.trace = []
        wire = Mock()
        wire.exists.return_value = wire.is_file.return_value = True
        wire.is_symlink.return_value = False
        seen = bytearray()
        pending = iter(chunks)

        def snapshot(mode):
            self.assertEqual(mode, 'rb')
            seen.extend(next(pending, b''))
            self.trace.append(len(seen))
            return BytesIO(seen)

        wire.open.side_effect = snapshot
        monitor = Mock()
        monitor.process.poll.return_value = 0 if exited else None
        monitor.remaining.return_value = 1

        def send(name, *, events):
            self.trace.append((name, events))
            return {}

        def pause(seconds):
            if seconds == 0.02:
                raise TimeoutError('no more captured bytes')
            self.trace.append(seconds)

        monitor.command.side_effect = send
        with patch.object(station.time, 'sleep', pause):
            frames = station._interact(monitor, wire, self.keys)
        out, err, _ = map(bytes, frames.channels)
        station.station_session.check(out + err, self.keys, TOKEN, True)

    def test_release_at_complete_line_only(self):
        first = HEAD + record(1, live.HEADER + ARM[:-4])
        second = record(1, ARM[-4:-1]) + record(1, b'\n')
        last = record(1, REST)
        self.replay(first, second[:-1], second[-1:], last)
        boundary = len(first + second)
        expected = [len(first), boundary - 1, boundary]
        events = self.keys.events()
        self.assertEqual(len(events), 24)
        for i in range(12):
            if i:
                expected.append(0.05)
            expected.append(('input-send-event', events[2*i:2*i+2]))
        self.assertEqual(self.trace, expected + [boundary + len(last)])

    def test_reject_before_input(self):
        for capture in (GOOD, record(3, b'wrong\n') + record(1, ARM),
                        HEAD + record(1, b'junk' + ARM), START + record(2, ARM),
                        HEAD + record(1, EDIT + ARM), HEAD + record(1, b'FORM CONTROL X\n' + ARM),
                        START + record(2, b'Failed to start Guest PID 1 sentinel')):
            with self.subTest(capture=capture):
                self.assertRaises(ValueError, self.replay, capture)
                self.assertEqual(self.trace, [len(capture)])
        self.assertRaisesRegex(ValueError, 'guest exited', self.replay, START, exited=True)
        self.assertEqual(self.trace, [])
        self.assertRaises(TimeoutError, self.replay, START[:-1])
        self.assertEqual(self.trace, [len(START) - 1] * 2)

    def test_no_second_release_or_false_receipt(self):
        for body in (ARM + REST, REST[len(EDIT):], REST.replace(EDIT, EDIT * 2)):
            with self.subTest(body=body):
                self.assertRaises(ValueError, self.replay, START, record(1, body))
                self.assertEqual(sum(isinstance(x, tuple) for x in self.trace), 12)
        self.assertRaises(TimeoutError, self.replay, START, record(1, REST)[:-1])
