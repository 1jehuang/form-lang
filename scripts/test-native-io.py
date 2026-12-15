#!/usr/bin/env python3
"""Fault and namespace controls for the production publisher. No guest required."""
import os
from pathlib import Path
import secrets
import stat
import tempfile
import unittest
from unittest.mock import patch

from native_artifact import publish, publish_bytes


class Publication(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = self.root / 'dump'
        self.source.write_bytes(bytes(range(256)))
        self.parent = self.root / 'out'
        self.parent.mkdir()
        self.target = self.parent / 'file'
        self.target.write_bytes(b'prior')

    def commit(self):
        publish(self.source, self.target, 256)

    def test_checked_publication(self):
        reference = self.source.read_bytes()
        for candidate in (reference[:-1], reference + b'x', b'x' + reference[1:]):
            with patch.object(os, 'open') as opened, self.assertRaises(ValueError):
                publish_bytes(candidate, self.target, reference)
            opened.assert_not_called()
            self.assertEqual(self.target.read_bytes(), b'prior')
        publish_bytes(reference, self.target, reference)
        self.assertEqual(self.target.read_bytes(), reference)

    def test_create(self):
        self.target.unlink()
        self.target = self.parent / '.hidden'
        self.commit()
        self.assertEqual(list(self.parent.iterdir()), [self.target])
        self.assertEqual(self.target.read_bytes(), self.source.read_bytes())

    def test_failures(self):
        cases = [(op, dict(side_effect=OSError('injected'))) for op in
                 ('open', 'fstat', 'write', 'fsync', 'pread', 'replace')]
        cases += [('write', dict(return_value=255)),
                  ('pread', dict(return_value=b'x' * 256)),
                  ('pread', dict(return_value=self.source.read_bytes() + b'x'))]
        for prior in (True, False):
            if not prior:
                self.target.unlink()
            before = list(self.parent.iterdir())
            for op, fault in cases:
                with self.subTest(prior=prior, op=op, fault=fault):
                    with patch.object(os, op, **fault), self.assertRaises(OSError):
                        self.commit()
                    self.assertEqual(list(self.parent.iterdir()), before)
                    if prior:
                        self.assertEqual(self.target.read_bytes(), b'prior')

    def test_stage_suffix(self):
        sync = os.fsync

        def extend(fd):
            os.write(fd, b'extra')
            sync(fd)

        with patch.object(os, 'fsync', extend), self.assertRaisesRegex(OSError, 'readback'):
            self.commit()
        self.assertEqual(self.target.read_bytes(), b'prior')
        self.assertEqual(list(self.parent.iterdir()), [self.target])

    def test_close_errors(self):
        close = os.close

        def release(fd):
            is_stage = stat.S_ISREG(os.fstat(fd).st_mode)
            close(fd)
            if is_stage == stage:
                raise OSError('close failed')

        # The stage close must succeed. Directory release follows commit.
        for stage in (True, False):
            with patch.object(os, 'close', release):
                if stage:
                    with self.assertRaisesRegex(OSError, 'close failed'):
                        self.commit()
                else:
                    self.commit()
            self.assertEqual(list(self.parent.iterdir()), [self.target])
            self.assertEqual(self.target.read_bytes(), b'prior' if stage else self.source.read_bytes())

    def test_cleanup_error(self):
        with patch.object(os, 'unlink', side_effect=OSError('unlink failed')), \
             patch.object(os, 'replace', side_effect=OSError('rename failed')), \
             self.assertRaisesRegex(OSError, 'rename failed'):
            self.commit()
        self.assertEqual(self.target.read_bytes(), b'prior')
        self.assertEqual(len(list(self.parent.iterdir())), 2)

    def test_collision(self):
        collision = self.parent / '.artifact-fixed'
        collision.write_bytes(b'other')
        with patch.object(secrets, 'token_hex', return_value='fixed'), \
             self.assertRaises(FileExistsError):
            self.commit()
        self.assertEqual(collision.read_bytes(), b'other')
        self.assertEqual(self.target.read_bytes(), b'prior')

    def test_nonregular(self):
        self.target.unlink()
        self.target.symlink_to(self.source)
        with self.assertRaises(ValueError):
            self.commit()
        self.assertTrue(self.target.is_symlink())
        self.target.unlink()
        os.mkfifo(self.target)
        with self.assertRaises(ValueError):
            self.commit()
        self.assertTrue(self.target.is_fifo())

    def test_parent_rename(self):
        pinned = self.root / 'moved'
        sync = os.fsync

        def move(fd):
            self.parent.rename(pinned)
            self.parent.mkdir()
            self.target.write_bytes(b'unrelated')
            sync(fd)

        with patch.object(os, 'fsync', move):
            self.commit()
        self.assertEqual((pinned / 'file').read_bytes(), self.source.read_bytes())
        self.assertEqual(self.target.read_bytes(), b'unrelated')

    def test_substitution(self):
        sync = os.fsync
        for stage in (True, False):
            def swap(fd):
                entry = next(self.parent.glob('.artifact-*')) if stage else self.target
                entry.rename(self.root / 'saved')
                entry.write_bytes(b'other')
                sync(fd)

            with patch.object(os, 'fsync', swap), self.assertRaisesRegex(OSError, 'entry changed'):
                self.commit()
            if stage:
                self.assertEqual(self.target.read_bytes(), b'prior')
                foreign = next(self.parent.glob('.artifact-*'))
                self.assertEqual(foreign.read_bytes(), b'other')
                foreign.unlink()
            else:
                self.assertEqual(self.target.read_bytes(), b'other')
                self.assertEqual(list(self.parent.iterdir()), [self.target])


if __name__ == '__main__':
    unittest.main()
