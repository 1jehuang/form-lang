"""Offline exchange contract. Never build an archive or launch a guest."""
from hashlib import sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import test_cow_media as cow
    from .test_cow_reassign import receipt
else:
    import test_cow_media as cow
    from test_cow_reassign import receipt


UPDATE = bytes(range(256)) * 8192
BEFORE = b'a' * 4096 + UPDATE
AFTER = b'b' * 4096 + UPDATE
CACHE = '/persist/profile/cache/value'
VALUE = '/persist/run/session/value'
LATEST = '/persist/profile/cache/latest'
MOVE = '/usr/bin/mv --exchange --no-copy -T /persist/profile/cache /persist/run/session'
SMALL = sha256(b'new child\n').hexdigest()
LARGE = sha256(UPDATE).hexdigest()
DIGESTS = f'{LARGE}  {CACHE}\n{SMALL}  {VALUE}\n{LARGE}  {LATEST}\n'.encode()


class DirectorySwapTests(unittest.TestCase):
    def setUp(self):
        def mock(module, name, **options):
            return self.enterContext(patch.object(module, name, **options))

        mock(cow.arch_userspace, '_files', return_value={})
        self.archive = mock(cow, '_archive')
        self.boot = mock(cow.vm, '_boot')
        mock(cow.cow_sectors, 'transition')
        mock(cow.cow_sectors, 'sectors', return_value=((4096, len(UPDATE), 257, len(UPDATE)),))
        self.verify = mock(cow.cow_tree, 'verify_swapped')
        self.read = cow._SWAPPED_ROWS + b'../../profile/current\n' + DIGESTS
        self.write = cow._EXCHANGED_ROWS + self.read

    def exercise(self, writer, reader):
        self.archive.side_effect = [b'writer', b'reader']
        self.boot.reset_mock()
        self.boot.side_effect = [writer, reader]
        return cow._swap_directories(None, None, None, BEFORE, UPDATE)

    def test_invalid_inputs(self):
        for before, update in [(None, UPDATE), (BEFORE, None), (BEFORE, bytearray(UPDATE)),
                               (BEFORE, UPDATE[:-1]), (b'', UPDATE)]:
            with self.assertRaises(ValueError):
                cow._swap_directories(None, None, None, before, update)
        self.archive.assert_not_called()
        self.boot.assert_not_called()

    def test_swap(self):
        self.verify.side_effect = lambda *_: self.assertEqual(self.boot.call_count, 2)
        self.assertEqual(self.exercise(receipt(0, self.write, AFTER), receipt(7, self.read, AFTER)), AFTER)
        self.verify.assert_called_once_with(None, AFTER, UPDATE)
        self.assertEqual([c.args[-2:] for c in self.boot.call_args_list],
                         [(b'writer', BEFORE), (b'reader', AFTER)])
        writer, reader = self.archive.call_args_list
        for archive in (writer, reader):
            self.assertFalse(archive.kwargs)  # Tool files are mocked out.
            for secret in (UPDATE, b'new child\n', LARGE.encode(), SMALL.encode()):
                self.assertIn(secret, archive.args[2:])
                self.assertNotIn(secret, archive.args[1])
        read = reader.args[1].removesuffix(b'exit 7\n')
        self.assertEqual(writer.args[1], cow._REASSIGNED_STAT + MOVE.encode() + b'\n' + read)
        self.assertEqual(writer.args[1].count(MOVE.encode()), 1)
        self.assertTrue(reader.args[1].endswith(b'exit 7\n'))
        self.assertTrue(read.startswith(cow._SWAPPED_STAT))
        for line in ('test ! -e /persist/run/session/latest', 'test ! -L /persist/run/session/latest',
                     f'/usr/bin/readlink {LATEST}', f'/usr/bin/sha256sum {CACHE} {VALUE} {LATEST}'):
            self.assertIn(line.encode(), read.splitlines())

    def test_refuse_invalid_receipts_before_verification(self):
        for cold in (False, True):
            code = 7 if cold else 0
            output = self.read if cold else self.write
            stale = output.replace(cow._SWAPPED_ROWS, cow._EXCHANGED_ROWS)
            faults = dict(status=receipt(1, output, AFTER), stale=receipt(code, stale, AFTER),
                          truncated=receipt(code, output[:-1], AFTER),
                          extra=receipt(code, output + b'junk', AFTER),
                          replay=receipt(code, self.write if cold else self.read, AFTER))
            for name, digest in [('latest', SMALL), ('value', LARGE)]:
                faults[name] = receipt(code, output.replace(digest.encode(), b'0' * 64), AFTER)
            for token in (b'../../profile/current', b'1234:90', LATEST.encode()):
                faults[token] = receipt(code, output.replace(token, b'wrong'), AFTER)
            if cold:
                faults['changed'] = receipt(7, output, BEFORE)
                faults['zero'] = receipt(0, output, AFTER)
            for name, bad in faults.items():
                with self.subTest(cold=cold, fault=name):
                    with self.assertRaises(ValueError):
                        self.exercise(receipt(0, self.write, AFTER) if cold else bad,
                                      bad if cold else receipt(7, self.read, AFTER))
                    self.assertEqual(self.boot.call_count, 2 if cold else 1)
                    self.verify.assert_not_called()


if __name__ == '__main__':
    unittest.main()
