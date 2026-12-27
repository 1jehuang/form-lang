"""Ordinary rename at the volume path limit. Synthetic receipts only."""
from types import SimpleNamespace
import unittest
from unittest.mock import call, patch

if __package__:
    from . import test_cow_media as cow
    from .test_cow_reassign import receipt
else:
    import test_cow_media as cow
    from test_cow_reassign import receipt


MARKER = b'a' * 32 + b'\n'
OK = b'FORM RENAME OK\n'
READ = MARKER + b'FT'
WRITER = receipt(0, OK, b'after')
COLD = receipt(7, READ, b'after')


class RenameTests(unittest.TestCase):
    def setUp(self):
        def stub(module, name, **kw):
            return self.enterContext(patch.object(module, name, **kw))

        stub(cow.secrets, 'token_hex', return_value='a' * 32)
        self.initial = stub(cow.cow_linux, 'initial', return_value=b'zero')
        self.client = stub(cow, '_save_client', return_value=b'client')
        self.archive = stub(cow, '_archive')
        self.boot = stub(cow.vm, '_boot')
        self.transition = stub(cow.cow_media, 'transition', return_value=SimpleNamespace(generation=2))
        self.inventory = stub(cow.cow_tree, 'verify_renamed')
        self.report = stub(cow, 'print', create=True)

    def exercise(self, writer=WRITER, reader=COLD):
        self.archive.side_effect = [b'writer', b'reader']
        self.boot.side_effect = [writer, reader]
        cow.rename('work', 'loader', 'flat')

    def test_commit_reopen_and_check_the_same_image(self):
        self.exercise()
        self.initial.assert_called_once_with('work', MARKER)
        self.client.assert_called_once_with('work', 'rename')
        deep = b'/'.join([b'a' * 255] * 7)
        read = b'/usr/bin/cat /persist/marker\ncd /persist/' + deep + b'\n'
        for parent in (b'fff', b'dst'):
            tail = parent + b'/' + b'r' * 251
            self.assertEqual(len(deep + b'/' + tail), 2047)
            read += b'/usr/bin/cat ' + tail + b'\n'
        self.assertEqual(self.archive.call_args_list, [
            call('work', b'/bin/check-rename\n', MARKER, **{'/bin/check-rename': b'client'}),
            call('work', read + b'exit 7\n', MARKER)])
        self.assertEqual(self.boot.call_args_list, [
            call('work', 'loader', 'flat', b'writer', b'zero'),
            call('work', 'loader', 'flat', b'reader', b'after')])
        self.transition.assert_called_once_with(b'zero', b'after')
        self.inventory.assert_called_once_with('work', b'after', MARKER)
        self.report.assert_called_once()

    def test_failed_write_does_not_advance(self):
        for code, out in [(67, b''), (0, OK[:-1]), (0, OK + MARKER), (7, OK)]:
            with self.subTest(code=code, out=out), self.assertRaises(ValueError):
                self.exercise(writer=receipt(code, out, b'after'))
        self.transition.assert_not_called()
        self.inventory.assert_not_called()
        self.report.assert_not_called()

    def test_failed_transition_does_not_reopen(self):
        self.transition.side_effect = ValueError('bad commit')
        with self.assertRaisesRegex(ValueError, 'bad commit'):
            self.exercise()
        self.boot.assert_called_once()
        self.inventory.assert_not_called()
        self.report.assert_not_called()

    def test_failed_read_does_not_reach_inventory(self):
        bad = [receipt(7, out, b'after') for out in
               (MARKER, b'FT', READ[:-1], MARKER + b'TF', READ + b'T')]
        bad.extend([receipt(0, READ, b'after'), receipt(7, READ, b'afteR')])
        for reader in bad:
            with self.subTest(reader=reader), self.assertRaises(ValueError):
                self.exercise(reader=reader)
        self.inventory.assert_not_called()
        self.report.assert_not_called()

    def test_linux_rejection_is_not_success(self):
        self.inventory.side_effect = ValueError('unexpected tree')
        with self.assertRaisesRegex(ValueError, 'unexpected tree'):
            self.exercise()
        self.report.assert_not_called()


if __name__ == '__main__':
    unittest.main()
