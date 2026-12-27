"""Offline exchange contract. Never build an archive or launch a guest."""
from hashlib import sha256
import shlex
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
LATEST = '/persist/run/session/latest'
MOVE = f'/usr/bin/mv --exchange --no-copy -T {CACHE} {VALUE}'
SMALL = sha256(b'new child\n').hexdigest()
LARGE = sha256(UPDATE).hexdigest()
DIGESTS = f'{SMALL}  {LATEST}\n{LARGE}  {VALUE}\n'.encode()


class ExchangeTests(unittest.TestCase):
    def setUp(self):
        def mock(module, name, **options):
            return self.enterContext(patch.object(module, name, **options))

        mock(cow.arch_userspace, '_files', return_value={})
        self.archive = mock(cow, '_archive')
        self.boot = mock(cow.vm, '_boot')
        mock(cow.cow_sectors, 'transition')
        mock(cow.cow_sectors, 'sectors', return_value=((4096, len(UPDATE), 257, len(UPDATE)),))
        self.verify = mock(cow.cow_tree, 'verify_exchanged')
        self.read = cow._EXCHANGED_ROWS + DIGESTS
        self.write = cow._REASSIGNED_ROWS + self.read

    def exercise(self, writer, reader):
        self.archive.side_effect = [b'writer', b'reader']
        self.boot.reset_mock()
        self.boot.side_effect = [writer, reader]
        return cow._exchange_tree(None, None, None, BEFORE, UPDATE)

    def check_stats(self, lines):
        paths = []
        for line in lines:
            self.assertFalse(set(line) & set(';&|<>`$\\'))
            args = shlex.split(line)
            self.assertEqual(args[0], '/usr/bin/stat')
            self.assertIn('%n %u:%g', args)
            start = args.index('%n %u:%g')
            self.assertIn(args[1:start], (['-c'], ['-L', '-c'], ['-c', '-L']))
            paths.extend(args[start + 1:])
        self.assertIn(CACHE, paths)
        self.assertIn(VALUE, paths)
        self.assertTrue(set(paths) <= {row.split()[0].decode() for row in cow._REASSIGNED_ROWS.splitlines()})

    def check_readback(self, lines):
        start = next(i for i, line in enumerate(lines) if line.startswith('/usr/bin/sha256sum '))
        self.check_stats(lines[:start])
        self.assertIn(lines[start:], ([f'/usr/bin/sha256sum {LATEST} {VALUE}'],
                                      [f'/usr/bin/sha256sum {LATEST}', f'/usr/bin/sha256sum {VALUE}']))

    def test_exchange(self):
        self.assertEqual(cow._exchanged_digests(UPDATE), DIGESTS)
        self.assertIn(f'{CACHE} 65537:65539\n'.encode(), cow._EXCHANGED_ROWS)
        self.assertIn(f'{VALUE} 70001:80001\n'.encode(), cow._EXCHANGED_ROWS)
        self.verify.side_effect = lambda *_: self.assertEqual(self.boot.call_count, 2)
        self.assertEqual(self.exercise(receipt(0, self.write, AFTER), receipt(7, self.read, AFTER)), AFTER)
        self.verify.assert_called_once_with(None, AFTER, UPDATE)
        self.assertEqual([c.args[-2:] for c in self.boot.call_args_list],
                         [(b'writer', BEFORE), (b'reader', AFTER)])
        writer, reader = self.archive.call_args_list
        for archive in (writer, reader):
            self.assertFalse(archive.kwargs)  # Tool files are mocked out.
        lines = writer.args[1].decode('ascii').splitlines()
        self.assertEqual(lines.count(MOVE), 1)
        index = lines.index(MOVE)
        self.check_stats(lines[:index])
        self.check_readback(lines[index + 1:])
        cold = reader.args[1].decode('ascii').splitlines()
        self.assertEqual(cold[-1], 'exit 7')
        self.check_readback(cold[:-1])

    def test_refuse_invalid_receipts_before_verification(self):
        for cold in (False, True):
            code = 7 if cold else 0
            output = self.read if cold else self.write
            stale = output.replace(cow._EXCHANGED_ROWS, cow._REASSIGNED_ROWS)
            faults = dict(status=receipt(1, output, AFTER), stale=receipt(code, stale, AFTER),
                          truncated=receipt(code, output[:-1], AFTER),
                          extra=receipt(code, output + b'junk', AFTER),
                          replay=receipt(code, self.write if cold else self.read, AFTER))
            for name, digest in [('latest', SMALL), ('value', LARGE)]:
                faults[name] = receipt(code, output.replace(digest.encode(), b'0' * 64), AFTER)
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
