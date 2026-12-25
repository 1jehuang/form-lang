import errno
import hashlib
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from sparse_root import stream

M = 1 << 20


def word(n):
    return n.to_bytes(8, "big")


class SparseRoot(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"])
        self.addCleanup(temp.cleanup)
        self.src, self.dst = [open(Path(temp.name) / name, "x+b", buffering=0)
                              for name in ("source", "target")]
        self.addCleanup(self.src.close)
        self.addCleanup(self.dst.close)
        self.src.write(b"a")
        self.dst.truncate(33 * 512 + 1)

    def test_records(self):
        high = 1 << 40
        n = high + 3
        self.src.seek(high + 2)
        self.src.write(b"z")
        expected = hashlib.sha256(b"Form/sparse-root/v1\0" + word(n) +
                                  word(0) + word(M) + b"a" + bytes(M - 1) +
                                  word(high) + word(3) + b"\0\0z").hexdigest()
        self.assertEqual(stream(self.src, n), expected)
        os.pwrite(self.src.fileno(), bytes(4096), M)
        self.dst.truncate(512 + n + 33 * 512)
        with patch.object(os, "pwrite", wraps=os.pwrite) as write:
            self.assertEqual(stream(self.src, n, dst=self.dst, start=512), expected)
            self.assertEqual([c.args[2] for c in write.call_args_list], [512, high + 512])
        self.assertEqual(os.pread(self.dst.fileno(), 3, high + 512), b"\0\0z")

    def test_ranges(self):
        for n, dst, start in [(2, None, 0), (1, self.src, 0), (1, self.dst, 512),
                              (1, self.dst, -1)]:
            with self.assertRaises(ValueError):
                stream(self.src, n, dst=dst, start=start)
        os.link(self.src.name, self.src.name + ".link")
        with self.assertRaises(ValueError):
            stream(self.src, 1)

    def test_io(self):
        for method, value in [("pread", b""), ("pwrite", 0), ("lseek", 1)]:
            with patch.object(os, method, return_value=value), self.assertRaises(ValueError):
                stream(self.src, 1, dst=self.dst)
        with patch.object(os, "lseek", side_effect=OSError(errno.EIO, "failure")):
            with self.assertRaises(OSError):
                stream(self.src, 1)

    def test_stats(self):
        real = os.fstat
        for field, delta in [("st_blocks", 1 << 20), ("st_ctime_ns", 1), ("st_mtime_ns", 1)]:
            first = real(self.src.fileno())
            from types import SimpleNamespace
            changed = SimpleNamespace(**{k: getattr(first, k) for k in dir(first) if k.startswith("st_")})
            setattr(changed, field, getattr(first, field) + delta)
            with patch.object(os, "fstat", side_effect=[first, changed]), self.assertRaises(ValueError):
                stream(self.src, 1)

    def test_overreport(self):
        n = 1025 * M
        self.src.truncate(n)
        for step, reads in [(0, 1), (1, 1024)]:
            with patch.object(os, "lseek", side_effect=(i * step * M for i in range(1025))), \
                    patch.object(os, "pread", return_value=bytes(M)) as read:
                with self.assertRaises(ValueError):
                    stream(self.src, n)
                self.assertEqual(read.call_count, reads)


if __name__ == "__main__":
    unittest.main()
