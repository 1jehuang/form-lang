"""Offline Linux edit receipts and cold exchange, using only synthetic bytes."""
from hashlib import sha256
from types import SimpleNamespace
import unittest
from unittest.mock import call, patch

if __package__:
    from . import test_cow_media as cow
else:
    import test_cow_media as cow


PAYLOAD = bytes(range(256)) * 8
REPLY = sha256(PAYLOAD).hexdigest().encode() + b'  /mnt/second\n'
MARKER = b'changed by linux\n'
EDIT = {'marker': MARKER, 'reply': REPLY, 'second': PAYLOAD}


class EditReceipt(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(cow.cow_linux.os, 'uname',
                                       return_value=SimpleNamespace(release='6.1+test')))
        self.rows = cow.cow_linux._expected(EDIT)
        clean = b'found 163840 bytes used, no error found'
        self.lines = [b'[    0.000] Linux version 6.1+test build', clean,
                      b'BTRFS EDITED', clean, b'BTRFS CHECK OK', b'BTRFS FILES',
                      *self.rows, b'BTRFS END', b'FORM CONTROL DONE']

    def check(self, lines, exchange=True):
        cow.cow_linux._receipt(b'\r\n'.join(lines) + b'\r\n', self.rows, exchange=exchange)

    def test_paired_allocations(self):
        def summary(used, csum, size):
            return [b'found %d bytes used, no error found' % used,
                    b'total csum bytes: %d' % csum, b'total tree bytes: 163840',
                    b'file data blocks allocated: %d' % size, b'referenced %d' % size]

        lines = [self.lines[0], *summary(176128, 12, 12288), b'BTRFS EDITED',
                 *summary(184320, 20, 20480), *self.lines[4:]]

        def check(serial, prior=12288, data=20480):
            cow.cow_linux._receipt(b'\n'.join(serial) + b'\n', self.rows, exchange=True,
                                   prior_bytes=prior, data_bytes=data)

        check(lines)
        for bad in (None, False, 0, -4096, cow.cow_sectors.LIMIT + 4096, 12289):
            for pair in ((bad, 20480), (12288, bad)):
                with self.subTest(budgets=pair), self.assertRaises(ValueError):
                    check(lines, *pair)
        for i in range(1, 12):
            before, line, after = lines[:i], lines[i], lines[i + 1:]
            wrong = line.replace(b"1", b"9").replace(b"2", b"8") if i != 6 else line + b"!"
            for change in ([], [line, line], [wrong],
                           [b'log: FORM SQL OK', line]):
                with self.subTest(i=i, change=change), self.assertRaises(ValueError):
                    check(before + change + after)
            with self.subTest(swap=i), self.assertRaises(ValueError):
                check(before + [after[0], line] + after[1:])
            if i != 6:
                moved = before + after
                moved.insert(7 if i < 6 else 2, line)
                with self.subTest(shift=i), self.assertRaises(ValueError):
                    check(moved)

    def test_edit_scope(self):
        self.check([b'boot noise', *self.lines])
        with self.assertRaises(ValueError):
            self.check(self.lines, exchange=False)
        for index, extra in [(0, b'Linux version 6.0 build'), (1, b'boot\rnoise'),
                             (2, b'log: BTRFS EDITED'), (3, b'/mnt/stale'),
                             (6, b'noise'), (-1, b'log: FORM CONTROL DONE'),
                             (len(self.lines), b'noise')]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                self.check(self.lines[:index] + [extra] + self.lines[index:])

    def test_exact_evidence(self):
        self.check(self.lines)
        with self.assertRaises(ValueError):
            self.check([b'Linux version 6.0 build', *self.lines[1:]])
        for i, line in enumerate(self.lines):
            before, after = self.lines[:i], self.lines[i + 1:]
            for change, replacement in [('missing', []), ('duplicate', [line, line]),
                                        ('suffix', [line + b'!'])]:
                with self.subTest(i=i, change=change), self.assertRaises(ValueError):
                    # The kernel build text after the release is unconstrained.
                    if i == 0 and change == 'suffix':
                        replacement = [line.replace(b'+test', b'+test2')]
                    self.check(before + replacement + after)
            if after:
                with self.subTest(swap=i), self.assertRaises(ValueError):
                    self.check(before + [after[0], line] + after[1:])


class ChallengeExchange(unittest.TestCase):
    def setUp(self):
        def stub(module, name, value):
            return self.enterContext(patch.object(module, name, return_value=value))

        self.first = b'.' * 128
        self.enterContext(patch.object(cow.cow_media, 'SIZE', len(self.first)))
        self.observe = stub(cow.cow_linux, '_observe', b'edited')
        stub(cow.secrets, 'token_hex', 'ab' * 16)
        self.updated = b'ab' * 16 + b'\n'
        self.archive = stub(cow, '_archive', b'carrier')
        self.boot = stub(cow.vm, '_boot', None)
        self.transition = stub(cow.cow_media, 'transition', SimpleNamespace(generation=2))

    def exchange(self, output):
        log = cow.vm._BANNER + b'\nForm Kernel: exit 0x0 \n'
        self.boot.return_value = ((0, output, b'', log), b'final')
        cow.exchange(None, None, None, self.first, PAYLOAD)

    def test_round_trip(self):
        with patch('builtins.print'):
            self.exchange(MARKER + REPLY + PAYLOAD)
        self.assertEqual(self.observe.call_args_list, [
            call(None, self.first, EDIT, exchange=True),
            call(None, b'final', {'marker': self.updated, 'second': PAYLOAD})])
        self.assertEqual(self.archive.call_args.args[2:], (REPLY, PAYLOAD))
        self.assertEqual(self.archive.call_args.kwargs, {'/replacement': self.updated})
        self.boot.assert_called_once_with(None, None, None, b'carrier', b'edited')
        self.transition.assert_called_once_with(b'edited', b'final')

    def test_stale_cold_output_stops_before_transition(self):
        for output in (MARKER + b'!' + REPLY[1:] + PAYLOAD,
                       MARKER + REPLY + PAYLOAD[::-1], MARKER + PAYLOAD + REPLY):
            with self.subTest(prefix=output[:32]), self.assertRaisesRegex(ValueError, 'cold receipt'):
                self.exchange(output)
        self.transition.assert_not_called()
        self.assertEqual(self.observe.call_args_list, [call(None, self.first, EDIT, exchange=True)] * 3)

    def test_preseeded_answers(self):
        with self.assertRaisesRegex(ValueError, 'already contains'):
            cow.cow_linux.edit(None, REPLY.ljust(len(self.first)), PAYLOAD)
        self.observe.assert_not_called()
        self.observe.return_value = self.updated
        with self.assertRaisesRegex(ValueError, 'replacement'):
            self.exchange(b'')
        self.archive.assert_not_called()
        self.boot.assert_not_called()


if __name__ == '__main__':
    unittest.main()
