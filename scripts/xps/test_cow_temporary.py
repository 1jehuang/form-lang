"""Offline anonymous-save orchestration with synthetic receipts only."""
import unittest
from unittest.mock import Mock, call, patch

if __package__:
    from . import test_cow_media as cow
    from .test_cow_reassign import receipt
else:
    import test_cow_media as cow
    from test_cow_reassign import receipt


MARKER = b'a' * 32 + b'\n'
TOKEN = b'b' * 32 + b'\n'
OK = b'FORM TMPFILE OK\n'
READ = MARKER + TOKEN
WRITER = receipt(0, OK, b'after')
COLD = receipt(7, READ, b'after')


class TemporaryTests(unittest.TestCase):
    def setUp(self):
        self.trace = Mock()

        def track(module, name, **options):
            mocked = self.enterContext(patch.object(module, name, **options))
            self.trace.attach_mock(mocked, name.lstrip('_'))

        track(cow.secrets, 'token_hex')
        track(cow.cow_linux, 'initial', return_value=b'zero')
        track(cow, '_save_client', return_value=b'client')
        track(cow.cow_linux, '_temporary')
        track(cow, '_archive')
        track(cow.vm, '_boot')
        track(cow.cow_media, 'transition', return_value=Mock(generation=2))
        track(cow.cow_linux, 'verify')
        self.enterContext(patch.object(cow, 'print', create=True))
        self.writer = [
            call.token_hex(16), call.token_hex(16),
            call.initial('work', MARKER), call.save_client('work'),
            call.temporary('work', b'zero', b'client', MARKER, TOKEN),
            call.archive('work', b'/bin/save-report\n', MARKER,
                         **{'/bin/save-report': b'client', '/token': TOKEN}),
            call.boot('work', 'loader', 'flat', b'writer', b'zero'),
        ]
        self.cold = self.writer + [
            call.transition(b'zero', b'after'),
            call.archive('work', b'/usr/bin/cat /persist/marker /persist/report\nexit 7\n',
                         MARKER, TOKEN),
            call.boot('work', 'loader', 'flat', b'reader', b'after'),
        ]

    def exercise(self, writer=WRITER, cold=COLD):
        self.trace.reset_mock()
        self.trace.token_hex.side_effect = ['a' * 32, 'b' * 32]
        self.trace.archive.side_effect = [b'writer', b'reader']
        self.trace.boot.side_effect = [writer, cold]
        cow.temporary('work', 'loader', 'flat')

    def test_publish_then_read_without_answers_then_inventory(self):
        self.exercise()
        self.assertEqual(self.trace.mock_calls, self.cold + [
            call.verify('work', b'after', {'marker': MARKER, 'report': TOKEN})])

    def test_writer_failure_stops_before_transition(self):
        for code, output in [(7, OK), (0, OK[:-1]), (0, OK + TOKEN), (0, READ)]:
            with self.subTest(code=code, output=output):
                with self.assertRaises(ValueError):
                    self.exercise(writer=receipt(code, output, b'after'))
                self.assertEqual(self.trace.mock_calls, self.writer)

    def test_transition_failure_stops_before_cold_archive(self):
        self.trace.transition.side_effect = ValueError('invalid generation')
        with self.assertRaisesRegex(ValueError, 'invalid generation'):
            self.exercise()
        self.assertEqual(self.trace.mock_calls, self.writer + [call.transition(b'zero', b'after')])

    def test_cold_failure_stops_before_inventory(self):
        faults = [receipt(0, READ, b'after'), receipt(7, READ, b'afteR')]
        faults.extend(receipt(7, output, b'after') for output in
                      (MARKER, TOKEN, TOKEN + MARKER, READ + TOKEN, READ[:-1], OK))
        for bad in faults:
            with self.subTest(cold=bad):
                with self.assertRaises(ValueError):
                    self.exercise(cold=bad)
                self.assertEqual(self.trace.mock_calls, self.cold)


if __name__ == '__main__':
    unittest.main()
