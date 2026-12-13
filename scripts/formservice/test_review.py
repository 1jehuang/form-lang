"""Reproducible packaging checks. Only test-owned temporary paths are used."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from review import archive, stage
from snapshot import snapshot
from verify_tree import CHECKER, FILES


class Review(unittest.TestCase):
    def test_reproducible(self):
        with tempfile.TemporaryDirectory() as d:
            output = Path(d) / 'review.tar'
            fingerprint, checksum = stage(output)
            self.assertEqual(output.stat().st_mode & 0o777, 0o400)
            self.assertEqual(sha256(output.read_bytes()).hexdigest(), checksum)
            with self.assertRaises(FileExistsError):
                stage(output)
            with snapshot() as root:
                duplicate = BytesIO()
                self.assertEqual(archive(root, duplicate), fingerprint)
                self.assertEqual(sha256(duplicate.getvalue()).hexdigest(), checksum)
                with tarfile.open(output) as tar:
                    files = [m for m in tar if not m.isdir()]
                    self.assertEqual([m.name for m in files], ['runtime/'+n for n in sorted(FILES)])
                    for item in files:
                        self.assertTrue(item.isreg())
                        name = item.name.removeprefix('runtime/')
                        self.assertEqual(item.mode, 0o555 if name == CHECKER else 0o444)
                        self.assertEqual(tar.extractfile(item).read(), (root / name).read_bytes())

    def test_transient_read_does_not_escape(self):
        # Simulate a different file while copying, restored before final tree check.
        with snapshot() as root:
            original = Path.read_bytes
            def switched(path):
                data = original(path)
                return data + b'changed' if path.name == 'formcheck' else data
            with patch.object(Path, 'read_bytes', switched), self.assertRaisesRegex(RuntimeError, 'changed'):
                archive(root, BytesIO())

    def test_failed_check_never_publishes(self):
        with tempfile.TemporaryDirectory() as d, patch('review.exercise', side_effect=RuntimeError):
            with self.assertRaises(RuntimeError):
                stage(Path(d) / 'review.tar')
            self.assertEqual(list(Path(d).iterdir()), [])


if __name__ == '__main__':
    unittest.main(verbosity=2)
