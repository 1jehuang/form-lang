"""Offline synthetic receipts only. Never run a guest or build an archive."""
from hashlib import sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import test_cow_media as cow
else:
    import test_cow_media as cow


SIZE = 2 << 20
PREVIOUS = b"previous inline value"
DATA = bytes(range(256)) * (SIZE // 256)
DIGEST = sha256(DATA).hexdigest().encode("ascii")
AFTER = bytes(4096) + DATA


def receipt(code, output, medium):
    log = cow.vm._BANNER + f"\nForm Kernel: exit {code:#x} \n".encode("ascii")
    return (code, output, b"", log), medium


class ReassignTests(unittest.TestCase):
    def setUp(self):
        def mock(module, name, **options):
            return self.enterContext(patch.object(module, name, **options))

        self.boot = mock(cow.vm, "_boot")
        mock(cow.arch_userspace, "_files", return_value={})
        self.archive = mock(cow, "_archive")
        self.random = mock(cow.secrets, "token_bytes", return_value=DATA)
        self.transition = mock(cow.cow_sectors, "transition")
        self.sectors = mock(cow.cow_sectors, "sectors", return_value=((4096, SIZE, 257, SIZE),))
        self.verify = mock(cow.cow_tree, "verify_reassigned")
        self.write = cow._OWNER_ROWS + PREVIOUS + cow._REASSIGNED_ROWS
        self.read = cow._REASSIGNED_ROWS + DIGEST + b"  /persist/run/session/latest\n"

    def exercise(self, *, write=None, read=None, code=7, after=AFTER, cold=AFTER):
        self.archive.side_effect = [b"writer", b"reader"]
        self.verify.reset_mock()
        self.boot.side_effect = [receipt(0, self.write if write is None else write, after),
                                 receipt(code, self.read if read is None else read, cold)]
        return cow._reassign_tree(None, None, None, b"before", PREVIOUS)

    def test_round_trip(self):
        self.assertEqual(self.exercise(), AFTER)
        self.random.assert_called_once_with(SIZE)
        writer, reader = self.archive.call_args_list
        self.assertIn(PREVIOUS, writer.args[2:])
        self.assertFalse(any(PREVIOUS in part for part in (writer.args[1], *writer.kwargs.values())))
        self.assertIn(DATA, writer.kwargs.values())
        for secret in (PREVIOUS, DATA, DIGEST):
            self.assertIn(secret, reader.args[2:])
            self.assertFalse(any(secret in part for part in (reader.args[1], *reader.kwargs.values())))
        self.assertEqual([call.args[-2:] for call in self.boot.call_args_list],
                         [(b"writer", b"before"), (b"reader", AFTER)])
        self.transition.assert_called_once_with(b"before", AFTER)
        self.verify.assert_called_once_with(None, AFTER, DATA)

    def test_invalid_write_stops_before_recovery(self):
        for size, length, options in ((SIZE - 1, SIZE, {}), (SIZE, SIZE - 1, {}),
                                      (SIZE, SIZE, dict(after=bytes(len(AFTER)))),
                                      (SIZE, SIZE, dict(write=self.write[:-1]))):
            with self.subTest(size=size, length=length, fault=list(options)):
                self.boot.reset_mock()
                self.sectors.return_value = ((4096, size, 257, length),)
                with self.assertRaises(ValueError):
                    self.exercise(**options)
                self.boot.assert_called_once()
                self.assertEqual(self.verify.call_count, 0)

    def test_invalid_recovery_stops_before_linux(self):
        for fault in (dict(code=0), dict(cold=b"modified"), dict(read=self.read[1:]),
                      dict(read=self.read.replace(DIGEST, b"0" * 64))):
            with self.subTest(fault=fault):
                with self.assertRaises(ValueError):
                    self.exercise(**fault)
                self.assertEqual(self.verify.call_count, 0)


if __name__ == "__main__":
    unittest.main()
