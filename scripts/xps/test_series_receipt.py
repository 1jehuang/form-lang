"""In-memory endpoint and hostile descriptor controls."""
import unittest
from struct import pack

if __package__:
    from . import persist_format as fmt
    from .series_receipt import recent
else:
    import persist_format as fmt
    from series_receipt import recent

P, B = fmt.PAGE, fmt.BANK


def body(epoch):
    return fmt.MAGIC + pack('<Q', epoch) + fmt.FOOTER


def pair(even, odd, override=None):
    image = bytearray(fmt.SIZE)
    image[:P] = fmt.ANCHOR
    for index, epoch in enumerate((even, odd), 1):
        data = override.get(index, body(epoch)) if override else body(epoch)
        prefix = pack('<8s3Q', b'PVHEAD01', epoch, len(data), fmt.crc32c(data))
        image[index*P:index*P+40] = prefix + pack('<Q', fmt.crc32c(prefix))
        image[index*B:index*B+len(data)] = data
    return bytes(image)


def flip(image, offset):
    changed = bytearray(image)
    changed[offset] ^= 1
    return bytes(changed)


class Receipt(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = pair(0, 1)
        cls.new = pair(2, 3)

    def reject(self, before, after, limit=P):
        self.assertRaises(ValueError, recent, before, after, limit)

    def test_order_and_unused_pages(self):
        self.assertEqual(recent(self.old, self.new, P), (3, body(2), body(3)))
        after = flip(pair(6, 5), B + P)
        for limit in (2*P, B):
            self.assertEqual(recent(self.old, after, limit), (6, body(5), body(6)))

    def test_epochs(self):
        self.reject(self.new, self.old)
        for epochs in ((0, 1), (2, 1), (2, 5), (3, 2), (2**63, 2**63-1)):
            self.reject(self.old, pair(*epochs))

    def test_bounds(self):
        for limit in (None, True, False, '4096', float(P), -P, 0, P-1, P+1, B+P):
            self.reject(self.old, self.new, limit)
        self.reject(None, self.new)
        self.reject(self.old, b'')
        for index in (1, 2):
            override = {index: fmt.MAGIC + bytes(P-63) + fmt.FOOTER}
            self.reject(pair(0, 1, override), self.new)
            self.reject(self.old, pair(2, 3, override))

    def test_previous_hidden_by_read(self):
        for offset in (B+8, B+72, B+P-1):
            changed = flip(self.new, offset)
            self.assertEqual(fmt.read(changed), (3, body(3)))
            self.reject(self.old, changed)
            self.reject(flip(self.old, offset), self.new)
        for invalid in (bytes(72), body(2)[:-1] + b'x'):
            changed = pair(2, 3, {1: invalid})
            self.assertEqual(fmt.read(changed), (3, body(3)))
            self.reject(self.old, changed)

    def test_geometry_checksums_padding_and_extent(self):
        for offset in (0, P+32, P+40, 2*P+32, 3*P-1, 3*P, B-1,
                       B+P, 2*B-1, 2*B+8, 2*B+72, 2*B+P, fmt.SIZE-1):
            with self.subTest(offset=offset):
                self.reject(self.old, flip(self.new, offset))


if __name__ == '__main__':
    unittest.main()
