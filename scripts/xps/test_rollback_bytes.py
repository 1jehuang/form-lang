"""Independent synthetic byte fixtures without SQL or storage."""

import unittest

if __package__:
    from .rollback_bytes import check, check_pages
else:
    from rollback_bytes import check, check_pages

NAME = b'/persist/settings.db'
LOG = NAME + b'-journal'
DB = bytearray(24576)
DB[:32] = b'SQLite format 3\0' + bytes.fromhex('1000010100402020 00000002 00000006')
DB[47], DB[59], DB[95], DB[-1] = 4, 1, 2, 255
DB = bytes(DB)


def body(*files):
    result = b'FORMV1\0\0'
    for name, data in files:
        for field in (len(name), 0o100644, len(data), 1, 2, 3, 4):
            result += field.to_bytes(8, 'little')
        result += name + data
    return result + bytes(56)


def word(n):
    return n.to_bytes(4, 'big')


def journal(order=(1, 2, 3, 4), nonce=0xffffffff):
    result = bytes.fromhex('d9d505f920a163d7 00000004') + word(nonce)
    result += bytes.fromhex('00000004 00000200 00001000') + bytes(484)
    for number in order:
        page = bytearray(4096)
        page[0], page[-1] = 17, 42
        for i in range(20):
            page[96 + 200 * i] = number + i
        result += word(number) + page + word((nonce + 20 * number + 190) % 2**32)
    return result


def flip(data, i):
    return data[:i] + bytes([data[i] ^ 1]) + data[i+1:]


def previous(log, db=DB):
    return body((NAME, db), (LOG, log))


NEW = body((NAME, DB))


class Rollback(unittest.TestCase):
    def test_detached_pages(self):
        log = journal()
        self.assertEqual(check_pages(DB, log), DB)
        for db, data in ((DB, log[:-1]), (DB[:-1], log), (DB, log + b'x'),
                         (bytearray(DB), log), (DB, bytearray(log)),
                         (flip(DB, 24), log), (DB, flip(log, 512))):
            self.assertRaises(ValueError, check_pages, db, data)

    def test_nonce_and_wrap(self):
        for nonce in (0, 0x12345678, 0xffffffff):
            self.assertEqual(check(previous(journal(nonce=nonce)), NEW), DB)

    def test_database(self):
        for i in [*range(32), *range(44, 48), *range(56, 60), *range(72, 96)]:
            bad = flip(DB, i)
            self.assertRaises(ValueError, check, previous(journal(), bad), body((NAME, bad)))
        for bad in (flip(DB, 24000), DB[:-1], DB + b'x'):
            self.assertRaises(ValueError, check, previous(journal(), bad), NEW)

    def test_records(self):
        log = journal()
        for order in ((1, 2, 3), (1, 2, 2, 4), (2, 1, 3, 4), (1, 2, 3, 5)):
            self.assertRaises(ValueError, check, previous(journal(order)), NEW)
        for bad in (log[:-1], log + b'x', log[:512] + log[4616:] + bytes(4104)):
            self.assertRaises(ValueError, check, previous(bad), NEW)
        for i in [*range(29), 511, 516 + 96, 516 + 3896, 4615, len(log)-1]:
            self.assertRaises(ValueError, check, previous(flip(log, i)), NEW)

    def test_rows(self):
        log = journal()
        old = previous(log)
        for bad in (body((LOG, log), (NAME, DB)), flip(old, 16), flip(old, 64),
                    flip(old, len(old)-1), NEW):
            self.assertRaises(ValueError, check, bad, NEW)
        self.assertRaises(ValueError, check, old, flip(NEW, 16))


if __name__ == '__main__':
    unittest.main()
