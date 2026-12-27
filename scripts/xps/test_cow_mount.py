"""Offline mount identity checks with synthetic boot receipts."""
import unittest
from unittest.mock import call, patch

if __package__:
    from . import test_cow_media as cow
    from .test_cow_reassign import receipt
else:
    import test_cow_media as cow
    from test_cow_reassign import receipt


MARKER = b'a' * 32 + b'\n'
OK = b'FORM BTRFS MOUNT OK\n'
SWAP = b'FORM DIRSWAP OK\n'
READ = OK + SWAP + MARKER


class MountTests(unittest.TestCase):
    def setUp(self):
        def stub(module, name, value):
            return self.enterContext(patch.object(module, name, return_value=value))

        self.token = stub(cow.secrets, 'token_hex', 'a' * 32)
        self.initial = stub(cow.cow_linux, 'initial', b'zero')
        self.client = stub(cow, '_save_client', b'client')
        self.archive = stub(cow, '_archive', b'reader')
        self.boot = stub(cow.vm, '_boot', receipt(7, READ, b'zero'))
        self.report = self.enterContext(patch.object(cow, 'print', create=True))

    def test_mount_client_then_cold_marker(self):
        cow.mounted('work', 'loader', 'flat')
        self.token.assert_called_once_with(16)
        self.initial.assert_called_once_with('work', MARKER)
        self.assertEqual(self.client.call_args_list, [call('work', 'mount'), call('work', 'swap')])
        self.archive.assert_called_once_with(
            'work', b'/bin/check-mount\n/bin/check-swap\n/usr/bin/cat /persist/marker\nexit 7\n',
            MARKER, **{'/bin/check-mount': b'client', '/bin/check-swap': b'client'})
        self.boot.assert_called_once_with('work', 'loader', 'flat', b'reader', b'zero')
        self.report.assert_called_once()

    def test_refuse_bad_receipt(self):
        faults = [(0, READ, b'zero'), (7, READ, b'zerO')]
        faults.extend((7, output, b'zero') for output in
                      (MARKER, OK, OK + MARKER, SWAP + MARKER, READ + MARKER,
                       OK + SWAP + b'b' * 32 + b'\n'))
        for code, output, final in faults:
            with self.subTest(code=code, output=output, final=final):
                self.boot.return_value = receipt(code, output, final)
                with self.assertRaises(ValueError):
                    cow.mounted('work', 'loader', 'flat')
                self.report.assert_not_called()
