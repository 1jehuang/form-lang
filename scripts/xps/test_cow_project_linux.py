"""Synthetic receipts only. Never create a Linux archive or run a guest."""
from hashlib import sha1, sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_project_linux as project
else:
    import cow_project_linux as project

linux = project.cow_linux
MARKER = b'a' * 32 + b'\n'
TOKEN = b'b' * 32 + b'\n'
HEAD = b'c' * 40
BLOB = sha1(b'blob 33\0' + TOKEN).hexdigest().encode()
DATA = bytes(3145695) + TOKEN
OBJECT = sha1(b'blob 3145728\0' + DATA).hexdigest().encode()
DIGEST = sha256(DATA).hexdigest().encode()
ALLOCATED = len(DATA) + 16384


class Project(unittest.TestCase):
    def setUp(self):
        self.sectors = self.enterContext(patch.object(linux.cow_sectors, 'sectors', return_value=(
            (0xd00000, len(DATA), 258, len(DATA)), (0x1000000, 16384, 259, 15000))))
        self.args = ('work', bytes(128 << 20), MARKER, TOKEN, HEAD)
        control = patch.object(linux, '_control', return_value=b'fake')
        check = patch.object(linux, '_check_image')
        self.control = control.start()
        self.check = check.start()
        self.addCleanup(control.stop)
        self.addCleanup(check.stop)

    def test_fixed_control(self):
        project.verify(*self.args)
        probe, extra = self.control.call_args.args
        self.assertEqual(extra, ('/usr/bin/git',))
        self.assertTrue(probe.startswith(linux._START) and probe.endswith(linux._UNMOUNT))
        for part in (b'btrfs check --readonly', b'ro,nosuid,nodev,noexec,nodiscard',
                     b'GIT_CONFIG_NOSYSTEM=1', b'GIT_CONFIG_GLOBAL=/dev/null',
                     b'GIT_OPTIONAL_LOCKS=0', b'HOME=/mnt/project', b'/usr/bin/git',
                     b'fsck --no-progress', b'--untracked-files=all', b'test ! -L',
                     b'/.[!.]*', b'/..?*', b'core.hooksPath=/dev/null'):
            self.assertIn(part, probe)
        for answer in (MARKER[:-1], TOKEN[:-1], HEAD, BLOB, OBJECT, DIGEST):
            self.assertNotIn(answer, probe)
            self.control.return_value = b'fake' + answer
            with self.assertRaises(ValueError):
                project.verify(*self.args)
        self.check.assert_called_once()
        self.assertEqual(self.check.call_args.kwargs, dict(exchange=False, data_bytes=ALLOCATED))
        self.assertEqual(self.check.call_args.args[:3], (*self.args[:2], b'fake'))

    def test_missing_or_duplicate_dataset(self):
        for runs in ((), self.sectors.return_value[:1] * 2):
            self.sectors.return_value = runs
            with self.assertRaisesRegex(ValueError, 'dataset extent'):
                project.verify(*self.args)
        self.check.assert_not_called()

    def test_invalid(self):
        for i, bad in ((1, b''), (2, MARKER.upper()), (3, TOKEN[:-1]), (3, bytearray(TOKEN)),
                       (4, HEAD + b'\n'), (4, HEAD.upper()), (4, HEAD.decode())):
            with self.assertRaises(ValueError):
                project.verify(*self.args[:i], bad, *self.args[i+1:])
        self.control.assert_not_called()
        self.check.assert_not_called()

    @patch.object(linux.os, 'uname')
    def test_receipt(self, uname):
        uname.return_value.release = 'fixture'
        project.verify(*self.args)
        expected = self.check.call_args.args[3]
        rows = [b'Linux version fixture test', b'found 3325952 bytes used, no error found',
                b'total csum bytes: 3088', b'total tree bytes: 163840',
                b'file data blocks allocated: 3162112', b'referenced 3162112',
                b'BTRFS CHECK OK', b'BTRFS FILES', b'/mnt/marker 33 644 0 0',
                sha256(MARKER).hexdigest().encode() + b'  /mnt/marker',
                b'/mnt/project/dataset 3145728 644 0 0', DIGEST + b'  /mnt/project/dataset',
                b'/mnt/project/note 33 644 0 0',
                sha256(TOKEN).hexdigest().encode() + b'  /mnt/project/note',
                b'BTRFS GIT refs/heads/main', b'BTRFS GIT ' + HEAD + b' refs/heads/main',
                b'BTRFS GIT ' + HEAD, b'BTRFS GIT checkpoint',
                b'BTRFS GIT 100644 blob ' + OBJECT + b'\tdataset',
                b'BTRFS GIT 100644 blob ' + BLOB + b'\tnote',
                b'BTRFS GIT 100644 ' + OBJECT + b' 0\tdataset',
                b'BTRFS GIT 100644 ' + BLOB + b' 0\tnote',
                b'/mnt/project/note committed ' + TOKEN.rstrip(), b'BTRFS END', b'FORM CONTROL DONE']
        out = b'\r\n'.join(rows) + b'\r\n'
        linux._receipt(out, expected, data_bytes=ALLOCATED)
        for row in rows:
            with self.assertRaises(ValueError):
                linux._receipt(out.replace(row + b'\r\n', b'!' + row + b'\r\n'), expected, data_bytes=ALLOCATED)
        for extra in (b'?? .hidden', b' M note', HEAD, b'origin', b'dangling commit', b''):
            with self.assertRaises(ValueError):
                linux._receipt(out.replace(b'BTRFS END', extra + b'\r\nBTRFS END'), expected, data_bytes=ALLOCATED)


if __name__ == '__main__':
    unittest.main()
