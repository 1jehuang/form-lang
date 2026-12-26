import unittest
from struct import pack_into

if __package__:
    from .persist_format import crc32c, initial, read, transition
else:
    from persist_format import crc32c, initial, read, transition

P = 4096
B = 1024 * P
EMPTY = b'FORMV1' + bytes(58)


def seal(buf, h):
    pack_into('<Q', buf, h + 32, crc32c(buf[h:h+32]))


def commit(old, epoch, body):
    buf = bytearray(old)
    h = (1 + epoch % 2) * P
    start = (1 + epoch % 2) * B
    buf[start:start+len(body)] = body
    pack_into('<3Q', buf, h + 8, epoch, len(body), crc32c(body))
    seal(buf, h)
    return bytes(buf)


class PersistentFormat(unittest.TestCase):
    def test_fixture(self):
        self.assertEqual(crc32c(b'123456789'), 0xe3069283)
        image = initial()
        self.assertEqual(len(image), 4 * B)
        self.assertEqual(image[B:B+64], EMPTY)
        self.assertEqual(read(image), (1, EMPTY))
        self.assertRaises(ValueError, read, image[:-1])
        self.assertRaises(ValueError, read, image + b'x')

    def test_headers(self):
        buf = bytearray(initial())
        for pos in (0, 8, 16, 24, 32, P-1, P+32, 2*P-1, 2*P+36, 3*P-1):
            buf[pos] ^= 1
            self.assertRaises(ValueError, read, bytes(buf))
            buf[pos] ^= 1
        for offset, value in ((0, 0), (8, 1), (8, 4), (8, 1 << 63),
                              (16, 63), (16, B+1), (24, 1 << 32)):
            buf = bytearray(initial())
            pack_into('<Q', buf, P + offset, value)
            seal(buf, P)
            self.assertRaises(ValueError, read, bytes(buf))

    def test_partial_and_no_fallback(self):
        buf = bytearray(initial())
        buf[B] ^= 1
        self.assertEqual(read(bytes(buf)), (1, EMPTY))
        buf[B] ^= 1
        for pos in (2*B, 2*B+63, 2*B+64, 2*B+P-1):
            buf[pos] ^= 1
            self.assertRaises(ValueError, read, bytes(buf))
            buf[pos] ^= 1
        for pos in (0, 6, 8, 63):
            body = bytearray(EMPTY)
            body[pos] ^= 1
            self.assertRaises(ValueError, read, commit(buf, 2, body))

    def test_successors(self):
        first = old = initial()
        self.assertRaises(ValueError, transition, old, old)
        for epoch, length in ((2, P+1), (3, P)):
            body = EMPTY[:8] + b'x' * (length-64) + bytes(56)
            new = commit(old, epoch, body)
            self.assertEqual(transition(old, new), (epoch, body))
            self.assertRaises(ValueError, transition, new, old)
            start = (1 + epoch % 2) * B
            buf = bytearray(new)
            for pos in (3*P, start-1, start + ((length+P-1)//P)*P,
                        (2-epoch%2)*B, 4*B-1):
                buf[pos] ^= 1
                changed = bytes(buf)
                self.assertEqual(read(changed), (epoch, body))
                self.assertRaises(ValueError, transition, old, changed)
                buf[pos] ^= 1
            h = (2-epoch%2)*P
            buf[h+24] ^= 1
            seal(buf, h)
            self.assertEqual(read(bytes(buf)), (epoch, body))
            self.assertRaises(ValueError, transition, old, bytes(buf))
            old = new
        self.assertRaises(ValueError, transition, first, old)

    def test_limits(self):
        maximum = (1 << 63) - 1
        old = commit(commit(initial(), maximum-2, EMPTY), maximum-1, EMPTY)
        body = EMPTY.ljust(B, b'\0')
        self.assertEqual(transition(old, commit(old, maximum, body)), (maximum, body))
        self.assertRaises(ValueError, read, commit(old, maximum+1, EMPTY))


if __name__ == '__main__':
    unittest.main()
