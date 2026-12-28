"""Offline controls for the paired direct-boot home directory probe."""
from hashlib import sha256
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_project as project
else:
    import cow_project as project


NOTE = b'1a' * 16 + b'\n'
HEAD = b'f2' * 20
STAMP = project.persist_service._STAMP
ENTRY = '/etc/form-control.sh'
NORMAL = b'#!/bin/sh\n' + STAMP + b'echo FORM LIVE\n'
TARGET = b'Reached target Form control target.\r\n'
FINISH = b'FORM LIVE 17\r\nFORM CONTROL DONE\r\n'
DATASET = sha256(bytes(3145695) + NOTE).hexdigest().encode()
LINE = (b'FORM PROJECT SAVED ' + HEAD + b' ' + NOTE[:-1] + b' '
        + sha256(NOTE).hexdigest().encode() + b'  note ' + DATASET + b'  dataset ' + DATASET + b'  -\r\n')
REOPEN = LINE.replace(b'SAVED', b'REOPENED')


class Project(unittest.TestCase):
    def root(self, note=None, script=NORMAL, extra=None):
        base = {ENTRY: script, **(extra or {})}
        with patch.object(project.compare, 'system_tree', return_value=base):
            return project._root({}, 'challenge', note)

    def test_guest_only_worktree(self):
        write, read = self.root(NOTE), self.root()
        self.assertEqual(write.pop('/etc/form-note'), NOTE)
        self.assertEqual(set(write), {ENTRY, '/home', '/etc/form-project.sh'})
        self.assertEqual(set(write), set(read))
        for tree, phase in ((write, b'SAVED'), (read, b'REOPENED')):
            self.assertIsNone(tree['/home'])
            self.assertIn(b'/etc/form-project.sh ' + phase + b' ', tree[ENTRY])
            self.assertEqual(tree[ENTRY].count(STAMP), 1)
            self.assertLess(tree[ENTRY].index(phase), tree[ENTRY].index(STAMP))
            self.assertNotIn(NOTE[:-1], repr(tree).encode())
        self.assertIn(b'g add note dataset', write['/etc/form-project.sh'])
        self.assertNotIn(b'/dev/zero', read['/etc/form-project.sh'])
        self.assertIn(b'g cat-file blob HEAD:dataset', read['/etc/form-project.sh'])
        self.assertIn(b'g commit ', write['/etc/form-project.sh'])
        self.assertNotIn(b'g commit ', read['/etc/form-project.sh'])
        self.assertIn(b'test ! -e /etc/form-note', read['/etc/form-project.sh'])

    def test_staging_refusals(self):
        for path in ('/home', '/home/guest', '/persist', '/persist/x', '/etc/form-note',
                     '/etc/form-note/x', '/etc/form-project.sh'):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.root(extra={path: None})
        for script in (NORMAL * 2, STAMP, b'echo FORM PROJECT\n' + NORMAL, b'', None):
            with self.assertRaises(ValueError):
                self.root(script=script)
        for note in (bytearray(NOTE), b'1' * 31 + b'\n', NOTE + b'\n', b'z' * 32 + b'\n'):
            with self.assertRaises(ValueError):
                self.root(note)

    def test_receipts(self):
        for line, expected in ((LINE, None), (REOPEN, HEAD)):
            out = TARGET + line + FINISH
            self.assertEqual(project._receipt(out, NOTE, expected), HEAD)
            for damaged in (out + line, out + b'FORM PROJECT FAILED\n', line + TARGET + FINISH,
                            TARGET + FINISH + line, out.replace(b'  note', b' note'),
                            out.replace(DATASET, b'0' * 64, 1), out.replace(DATASET + b'  -', b'0' * 64 + b'  -'),
                            out.replace(HEAD, b'0' * 40), out.replace(HEAD, HEAD[:39]),
                            out.replace(NOTE[:-1], b'0' * 32), out.replace(b'FORM LIVE', b'LIVE'),
                            out.replace(sha256(NOTE).hexdigest().encode(), b'1' * 64),
                            out.replace(line, REOPEN if line is LINE else LINE)):
                with self.subTest(damaged=damaged), self.assertRaises(ValueError):
                    project._receipt(damaged, NOTE, expected)
        for prior in (b'1' * 40, bytearray(HEAD), HEAD[:-1]):
            with self.assertRaises(ValueError):
                project._receipt(TARGET + REOPEN + FINISH, NOTE, prior)

    def test_cold_media(self):
        volume = b'private test bytes'
        out = (TARGET + REOPEN + FINISH, b'', project.vm._BANNER)
        root = SimpleNamespace(archive=b'fresh root', selector='test')
        with (patch.object(project, '_root', return_value={}),
              patch.object(project.tempfile, 'TemporaryDirectory') as temp,
              patch.object(project.root_media, 'prepare_system') as prepare,
              patch.object(project.compare, 'live_service'), patch.object(project.vm, '_boot') as boot):
            temp.return_value.__enter__.return_value = '.'
            prepare.return_value.by_uuid.return_value = root
            boot.return_value = out, volume
            call = (None, None, None, {}, volume, NOTE, HEAD)
            self.assertEqual(project._session(*call), (volume, HEAD))
            boot.return_value = out, volume + b'!'
            with self.assertRaisesRegex(ValueError, 'changed'):
                project._session(*call)
            boot.reset_mock()
            for root.archive in (HEAD, NOTE, DATASET):
                with self.assertRaisesRegex(ValueError, 'answer'):
                    project._session(*call)
            boot.assert_not_called()
