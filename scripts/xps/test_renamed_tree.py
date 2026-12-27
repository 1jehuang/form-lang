"""Synthetic Linux receipt tests. Never start a guest."""
import hashlib
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_tree
else:
    import cow_tree


MARKER = b"0123456789abcdef" * 2 + bytes([10])


class RenameReceipt(unittest.TestCase):
    def setUp(self):
        self.inspect = self.enterContext(patch.object(cow_tree.cow_media, "inspect"))
        self.control = self.enterContext(patch.object(cow_tree.cow_linux, "_control"))
        self.control.return_value = b"archive"
        self.check = self.enterContext(patch.object(cow_tree.cow_linux, "_check_image"))

    def test_exact_inventory(self):
        cow_tree.verify_renamed(None, b"disk", MARKER)
        self.inspect.assert_called_once_with(b"disk")
        guard = b'test "$2" -le 3\n'
        self.assertEqual(cow_tree._LIST.count(guard), 1)
        script = cow_tree._LIST.replace(guard, b'test "$2" -le 8\n')
        self.control.assert_called_once_with(cow_tree.cow_linux._START + script,
                                             ("/usr/bin/readlink",))
        part = b"a" * 255 + b"/"
        base = b"/mnt/" + part * 7
        dst = base + b"dst/" + b"r" * 251
        fff = base + b"fff/" + b"r" * 251
        for path in (dst, fff):
            self.assertEqual(len(path.removeprefix(b"/mnt/")), 2047)

        def digest(body):
            return hashlib.sha256(body).hexdigest().encode()

        self.check.assert_called_once_with(None, b"disk", b"archive", [
            *[b"/mnt/" + (part * n)[:-1] + b" 41c0 0 0 1" for n in range(1, 8)],
            base + b"dst 41c0 0 0 1", dst + b" 8180 0 0 1 1",
            digest(b"T") + b"  " + dst,
            base + b"fff 41c0 0 0 1", fff + b" 8180 0 0 1 1",
            digest(b"F") + b"  " + fff,
            b"/mnt/marker 81a4 0 0 1 33", digest(MARKER) + b"  /mnt/marker",
        ])

    def test_depth_guard(self):
        for script in (b"", cow_tree._LIST * 2):
            with patch.object(cow_tree, "_LIST", script), self.assertRaises(ValueError):
                cow_tree.verify_renamed(None, b"disk", MARKER)
        self.control.assert_not_called()
        self.check.assert_not_called()

    def test_strict_receipt(self):
        cow_tree.verify_renamed(None, b"disk", MARKER)
        rows = self.check.call_args.args[3]
        self.assertEqual(len(rows), 15)  # 12 entries plus three hashes
        linux = cow_tree.cow_linux

        def verify(actual):
            out = b"\n".join([b"Linux version synthetic test",
                              b"found 163840 bytes used, no error found",
                              b"BTRFS CHECK OK", b"BTRFS FILES", *actual,
                              b"BTRFS END", linux.linux_control._DONE])
            linux._receipt(out, rows)

        with patch.object(linux, "os") as system:
            system.uname.return_value.release = "synthetic"
            verify(rows)
            for bad in (rows[7:], rows + [b"/mnt/.hidden"], rows[::-1],
                        rows[:9] + [rows[12]] + rows[10:]):
                with self.assertRaises(ValueError):
                    verify(bad)
            for old, new in ((b"a/", b"/"), (b"r ", b" "), (b"41c0", b"41ed"),
                             (b"8180", b"81a4"), (b"0 0 1", b"1 0 1"),
                             (b"dst", b"src"), (b"marker", b"moved")):
                with self.subTest(old=old), self.assertRaises(ValueError):
                    verify([row.replace(old, new) for row in rows])

    def test_invalid_marker(self):
        for bad in (MARKER.decode(), bytearray(MARKER), MARKER.upper(), MARKER[:-1],
                    MARKER[1:], b"0" + MARKER, MARKER + bytes([10]), b"g" + MARKER[1:]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                cow_tree.verify_renamed(None, b"disk", bad)
        self.inspect.assert_not_called()
        self.control.assert_not_called()
        self.check.assert_not_called()

    def test_leak(self):
        self.control.return_value = b"prefix" + MARKER + b"suffix"
        with self.assertRaises(ValueError):
            cow_tree.verify_renamed(None, b"disk", MARKER)
        self.check.assert_not_called()

    def test_bad_image(self):
        self.inspect.side_effect = ValueError("bad image")
        with self.assertRaises(ValueError):
            cow_tree.verify_renamed(None, b"disk", MARKER)
        self.control.assert_not_called()
        self.check.assert_not_called()
