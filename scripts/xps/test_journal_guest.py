"""Inert journal protocol fixtures. Never launch a shell or database."""
from hashlib import sha256
import os
import unittest
from unittest.mock import patch

if __package__:
    from . import journal_guest as guest
else:
    import journal_guest as guest


KEY = b'0123456789abcdef' * 2
START = b'FORM SQL START\n'
RESULT = (b'ok\nFORM SQL RECORD ' + KEY + b' 2 8251\n'
          b'FORM SQL COUNT 1\nFORM CONTROL DONE\n')


class JournalGuest(unittest.TestCase):
    def test_challenge(self):
        guest._token(KEY)
        for bad in (KEY.decode(), bytearray(KEY), KEY.upper(), KEY[:-1], KEY + b'a',
                    KEY + b'\n', KEY[:-1] + b"'", KEY[:-1] + b'g', b''):
            for fn in (guest._token, guest._script, lambda k: guest._expected(k, True),
                       lambda k: guest._expected(k, False)):
                with self.subTest(key=bad, fn=fn), self.assertRaises(ValueError):
                    fn(bad)
        with self.assertRaises(ValueError):
            guest._expected(None, False)

    def test_scripts(self):
        writer = guest._script(KEY)
        reader = guest._script(None)
        self.assertEqual(writer.count(KEY), 1)
        self.assertNotIn(KEY, reader)
        self.assertNotRegex(reader, rb'[0-9a-f]{32}')
        self.assertNotRegex(reader, rb'INSERT|UPDATE|CREATE|BEGIN|ROLLBACK|COMMIT|mkdir')
        self.assertIn(b'test -f /persist/settings.db\n', reader)
        self.assertIn(b'test ! -e /persist/settings.db\n', writer)
        for script, mode in ((writer, b''), (reader, b'-readonly ')):
            self.assertEqual(script.count(b'/usr/bin/sqlite3'), 1)
            self.assertIn(b'/usr/bin/sqlite3 -batch -bail -noheader ' + mode
                          + b'/persist/settings.db "', script)
            self.assertIn(b'test ! -e /persist/settings.db-journal\n', script)
        query = b'PRAGMA integrity_check;'
        self.assertIn(query, reader)
        self.assertEqual(writer[writer.index(query):], reader[reader.index(query):])
        cursor = 0
        for step in (b'PRAGMA journal_mode=DELETE;', b'PRAGMA synchronous=EXTRA;',
                     b'BEGIN IMMEDIATE;', b'INSERT INTO settings VALUES(1, ' + b"'" + KEY + b"'",
                     b'COMMIT;', b'BEGIN IMMEDIATE;', b"value='discarded'", b'ROLLBACK;',
                     b'BEGIN IMMEDIATE;', b'SET revision=2 WHERE id=1 AND revision=1;',
                     b'COMMIT;', query):
            cursor = writer.index(step, cursor) + len(step)

    def test_receipts(self):
        for write in (False, True):
            frame = START + (b'delete\n3\n' if write else b'') + RESULT
            self.assertEqual(guest._expected(KEY, write), frame)
            valid = b'boot\n' + frame
            guest._linux(valid, frame)
            guest._linux(valid.replace(b'\n', b'\r\n'), frame)
            for bad in (b'boot' + frame, valid + b'\n', valid[:-1], valid + frame,
                        START + valid, b'FORM CONTROL DONE\n' + valid,
                        valid.replace(START, START + START), valid.replace(KEY, KEY.upper()),
                        valid.replace(KEY, KEY[:16] + b'\n' + KEY[16:]),
                        valid.replace(b' 2 8251', b' 9 8251'), valid.replace(b'COUNT 1', b'COUNT 2'),
                        valid.replace(b'ok\n', b'ok\nnoise\n'), valid.replace(b'\n', b'\r'),
                        b'boot\n' + guest._expected(KEY, not write), bytearray(valid)):
                with self.subTest(write=write, bad=bad), self.assertRaises(ValueError):
                    guest._linux(bad, frame)
            with self.assertRaises(ValueError):
                guest._linux(valid, bytearray(frame))

    def test_mounted_receipt(self):
        # The last reader gets no database copy and no challenge literal.
        script = guest._MOUNTED
        self.assertIn(b'-readonly -batch -bail -noheader /mnt/settings.db ', script)
        self.assertIn(b'integrity_check;', script)
        self.assertNotIn(KEY, script)
        self.assertNotRegex(script, rb'INSERT|UPDATE|DELETE|CREATE|BEGIN|ROLLBACK|COMMIT')
        token = b'c' * 32 + b'\n'
        db = b'x' * 24576
        rows = [b'/mnt/marker 33 644 0 0', sha256(token).hexdigest().encode() + b'  /mnt/marker',
                b'/mnt/settings.db 24576 644 0 0',
                sha256(db).hexdigest().encode() + b'  /mnt/settings.db',
                b'BTRFS SQL ok', b'FORM SQL RECORD ' + KEY + b' 2 8251', b'FORM SQL COUNT 1']
        self.assertEqual(rows, guest._disk_rows(token, db, KEY))
        for marker, data, key in ((token, db[:-1], KEY), (token, db, KEY[:-1]),
                                  (token[1:], db, KEY), (token, bytearray(db), KEY)):
            self.assertRaises(ValueError, guest._disk_rows, marker, data, key)
        lines = [b'Linux version ' + os.uname().release.encode() + b' fixture',
                 b'found 188416 bytes used, no error found', b'total csum bytes: 24',
                 b'total tree bytes: 163840', b'file data blocks allocated: 24576',
                 b' referenced 24576', b'BTRFS CHECK OK', b'BTRFS FILES', *rows,
                 b'BTRFS END', b'FORM CONTROL DONE']
        read = guest.cow_linux._receipt
        read(b'\r\n'.join(lines), rows, data_bytes=24576)
        for i in range(len(lines)):
            self.assertRaises(ValueError, read, b'\n'.join(lines[:i] + lines[i+1:]),
                              rows, data_bytes=24576)
        for bad in ([rows[-1]] + lines, lines[:3] + [lines[2]] + lines[3:],
                    [row.replace(KEY, b'0' * 32) for row in lines]):
            self.assertRaises(ValueError, read, b'\n'.join(bad), rows, data_bytes=24576)

    def test_packaged_roots(self):
        arch = guest.arch_userspace
        with patch.object(arch, '_files', return_value={}) as files:
            self.assertIs(guest._files(), files.return_value)
            files.assert_called_once_with(('/bin/sh', '/usr/bin/mkdir', '/usr/bin/sleep',
                                           '/usr/bin/sqlite3'))
        metadata = '(RUNPATH) [/usr/lib]\n(NEEDED) [libsqlite3.so.0]'
        self.assertEqual(list(arch._dependencies(metadata)), ['/usr/lib/libsqlite3.so.0'])
        for bad in ('(RPATH) [/usr/lib]', '(RUNPATH) [/usr/lib/]', '(RUNPATH) [/usr/lib:/tmp]'):
            with self.assertRaises(ValueError):
                list(arch._dependencies(bad))
