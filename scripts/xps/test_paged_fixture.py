"""Independent sparse, in-memory pages. No filesystem inputs."""
import unittest
from struct import pack, pack_into

if __package__:
    from . import paged_fixture as p
else:
    import paged_fixture as p

M, N, S = 1 << 20, 16384, 4096
DATA = 32*M


def crc(data):
    n = 0xffffffff
    for byte in data:
        n ^= byte
        for _ in range(8):
            n = (n >> 1) ^ (0x82f63b78 if n & 1 else 0)
    return pack('<I', n ^ 0xffffffff)


def seal(b):
    return crc(b[32:])+bytes(28)+bytes(b[32:])


def key(obj, kind, off=0):
    return pack('<QBQ', obj, kind, off)


class Image(dict):
    def seek(self, at):
        self.at = at

    def read(self, size):
        if size not in (S, N) or self.at % S:
            raise AssertionError('unbounded or misaligned read')
        return self.get(self.at, bytes(S))


def fixture(split=False):
    image = Image()

    def chunk(base, flags):
        copies = 1 if flags == 1 else 2
        span = 320*M if copies == 1 else M
        return (key(256, 228, base),
                pack('<4Q3I2H', span, 2, 65536, flags, 65536, 65536, S, copies, 1)
                + b''.join(pack('<QQ16x', 1, base+i*M) for i in range(copies)))

    s = bytearray(S)
    pack_into('<Q8x8sQQQ', s, 48, 65536, b'_BHRfS_M', 5, 4*M, 2*M)
    pack_into('<Q16xQ5IQ', s, 112, 4095730847744, 1, S, N, N, S, 129, 5)
    pack_into('<QQ', s, 201, 1, 4095730847744)
    system = chunk(2*M, 34)
    s[811:940] = b''.join(system)
    image[65536] = seal(s)

    def node(addr, owner, items, level=0):
        b = bytearray(N)
        pack_into('<Q', b, 48, addr)
        pack_into('<QQIB', b, 80, 5, owner, len(items), level)
        top = N
        for i, (name, payload) in enumerate(items):
            if level:
                pack_into('<17sQQ', b, 101+33*i, name, payload, 5)
            else:
                top -= len(payload)
                b[top:top+len(payload)] = payload
                pack_into('<17sII', b, 101+25*i, name, top-101, len(payload))
        image[addr] = image[addr+M] = seal(b)

    node(2*M, 3, [(key(1, 216, 1), s[201:299]), system, chunk(4*M, 36), chunk(DATA, 1)])
    roots = []
    for i, obj in enumerate((5, 7, 256), 1):
        item = bytearray(239)
        pack_into('<Q8xQ', item, 160, 5, 4*M+i*N)
        item[238] = int(obj == 7)
        roots.append((key(obj, 132), item))
    node(4*M, 1, roots)

    def entry(i, obj, label, kind=1, dtype=1):
        return key(256, 96, i), key(obj, kind)+pack('<10xHB', len(label), dtype)+label

    node(4*M+N, 5, [entry(2, 256, b'@', 132, 2)])
    files = [entry(2, 257, b'episode'), entry(3, 258, b'late')]
    for obj, addr, length in [(257, DATA, 18*M), (258, DATA+256*M, 131072)]:
        files.append((key(obj, 1), pack('<16xQ', length)))
        if split and obj == 258:
            length //= 2
            files.append((key(obj, 108), pack('<8xQ4xB4Q', length, 1, addr, length, 0, length)))
            files.append((key(obj, 108, length),
                          pack('<8xQ4xB4Q', length, 1, DATA+64*M, length, 0, length)))
        else:
            files.append((key(obj, 108), pack('<8xQ4xB4Q', length, 1, addr, length, 0, length)))
    node(4*M+3*N, 256, files)
    pointers = []
    digest = crc(bytes(S))
    for i in range(17):
        addr = 4*M+(4+i)*N
        name = key(2**64-10, 128, DATA+4000*i*S)
        pointers.append((name, addr))
        node(addr, 7, [(name, digest*4000)])
    node(4*M+2*N, 7, pointers, 1)
    return image


class TestPaged(unittest.TestCase):
    def test_refusals(self):
        with self.assertRaisesRegex(ValueError, 'unknown'):
            p.edits(None, 'bad')
        with self.assertRaisesRegex(ValueError, 'super'):
            p.inspect(Image())
        image = fixture()
        image[4*M] = bytes(N)
        with self.assertRaisesRegex(ValueError, 'DUP'):
            p.inspect(image)
        image[4*M] = image[5*M]
        image[DATA+256*M] = bytes(S-1)
        with self.assertRaisesRegex(ValueError, 'short'):
            p.inspect(image)
        image[DATA+256*M] = bytes([1])*S
        with self.assertRaisesRegex(ValueError, 'sector checksum'):
            p.inspect(image)

    def test_target(self):
        image = fixture()
        self.assertEqual(p.inspect(image), dict(tuples=68000, leaves=17, level=1,
                         late_extents=((DATA+256*M, 131072, 65536),), episode_leaves=2,
                         late_last=(DATA+256*M+31*S, 65567)))

    def test_mutations(self):
        source = fixture()
        for case, reason in [('pivot', 'pivot'), ('generation', 'generation'),
                             ('packing', 'packing'), ('key', 'pivot|checksum key'),
                             ('checksum', 'sector checksum'), ('data', 'sector checksum')]:
            with self.subTest(case=case):
                image = Image(source)
                edits = p.edits(image, case)
                self.assertIsInstance(edits, tuple)
                if case == 'data':
                    self.assertEqual(len(edits), 1)
                    self.assertEqual(edits[0][0], DATA+256*M+31*S)
                else:
                    self.assertEqual(len(edits), 2)
                    self.assertEqual(edits[0][1:], edits[1][1:])
                    self.assertEqual(edits[1][0]-edits[0][0], M)
                for pos, old, new in edits:
                    self.assertEqual(old, source.get(pos, bytes(S)))
                    self.assertEqual(len(old), len(new))
                    self.assertNotEqual(old, new)
                    if case != 'data':
                        self.assertEqual(len(new), N)
                        self.assertEqual(new, seal(new))
                    image[pos] = new
                with self.assertRaisesRegex(ValueError, reason):
                    p.inspect(image)

    def test_last_sector_must_also_be_late(self):
        with self.assertRaisesRegex(ValueError, 'late ordinal'):
            p.inspect(fixture(split=True))

    def test_too_early(self):
        image = fixture()
        addr = 4*M+3*N
        page = bytearray(image[addr])
        pack_into('<Q', page, page.index(pack('<Q', DATA+256*M)), DATA+64*M)
        image[addr] = image[addr+M] = seal(page)
        with self.assertRaisesRegex(ValueError, 'late ordinal'):
            p.inspect(image)


if __name__ == '__main__':
    unittest.main()
