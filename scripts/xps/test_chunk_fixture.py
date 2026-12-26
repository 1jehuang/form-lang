"""Offline generated metadata only. No image or device access."""
import unittest
from struct import pack, pack_into

if __package__:
    from . import chunk_fixture as c
else:
    import chunk_fixture as c

M = 1 << 20
BASE = 2*M


class Source(dict):
    def seek(self, at):
        self.at = at

    def read(self, size):
        assert size in (4096, c.NODE)
        return self[self.at][:size]


def seal(block):
    return c._crc(block) + bytes(block[32:])


def chunk(length, flags, *positions):
    return (pack('<QQQQIIIHH', length, 2, 65536, flags, 65536, 65536,
                 4096, len(positions), 1) +
            b''.join(pack('<QQ16s', 1, p, b'D'*16) for p in positions))


def fixture():
    src = Source()
    system = chunk(8*M, 34, BASE, BASE+8*M)
    dev = pack('<QQQIII', 1, c.SIZE, c.EXPECTED[2], 4096, 4096, 4096)
    dev += bytes(30) + b'D'*16 + b'F'*16
    s = bytearray(4096)
    pack_into('<16sQ8x8sQ8xQ', s, 32, b'F'*16, 65536, b'_BHRfS_M', 10, BASE)
    pack_into('<Q16xQ5IQ', s, 112, c.SIZE, 1, 4096, c.NODE, c.NODE, 4096, 129, 10)
    s[199] = 1
    s[201:299] = dev
    s[811:940] = pack('<QBQ', 256, 228, BASE) + system
    src[65536] = seal(s)

    def node(addr, level, count):
        data = bytearray(c.NODE)
        pack_into('<16sQ24xQQIB', data, 32, b'F'*16, addr, 10, 3, count, level)
        return data

    def put(addr, block):
        src[addr] = src[addr+8*M] = seal(block)

    items = [(c.DEV, dev), ((256, 228, BASE), system),
             ((256, 228, 10*M), chunk(8*M, 36, 18*M, 26*M))]
    pos = 34*M
    for i in range(2372):
        length = 8*M if not i else 1024*M
        items.append(((256, 228, pos), chunk(length, 1, pos)))
        pos += length
    root = node(BASE, 1, 16)
    for i in range(16):
        group = items[150*i:150*(i+1)]
        addr = BASE + (i+1)*c.NODE
        pack_into('<QBQQQ', root, 101+33*i, *group[0][0], addr, 10)
        leaf = node(addr, 0, len(group))
        top = c.NODE
        for j, (key, payload) in enumerate(group):
            top -= len(payload)
            leaf[top:top+len(payload)] = payload
            pack_into('<QBQII', leaf, 101+25*j, *key, top-101, len(payload))
        put(addr, leaf)
    put(BASE, root)
    return src


class Controls(unittest.TestCase):
    def test_controls(self):
        src = fixture()
        self.assertEqual(c.inspect(src), (16, 2374, 2545883807744))
        for case, addr, field in [('separator', BASE, 143), ('generation', BASE, 159),
                                  ('usage', BASE+c.NODE, c.NODE-98+16),
                                  ('overlap', BASE+2*c.NODE, c.NODE-80+56)]:
            with self.subTest(case=case):
                changed = Source(src)
                plan = c.edits(src, case)
                self.assertEqual([p for p, _, _ in plan], [addr, addr+8*M])
                for p, old, new in plan:
                    self.assertEqual(old, src[p])
                    self.assertEqual(new, seal(new))
                    self.assertEqual(old[32:field], new[32:field])
                    self.assertNotEqual(old[field:field+8], new[field:field+8])
                    self.assertEqual(old[field+8:], new[field+8:])
                    changed[p] = new
                with self.assertRaisesRegex(ValueError, case):
                    c.inspect(changed)

    def test_refusals(self):
        src = fixture()
        with self.assertRaises(ValueError):
            c.edits(src, 'other')
        for addr, offset, value, reason in [
                (65536, 112, c.SIZE+4096, 'geometry'),
                (BASE, 118, BASE+8*M, 'pointer'),
                (BASE+c.NODE, c.NODE-98-112-112-80+56, c.SIZE, 'stripe bounds')]:
            changed = Source(src)
            data = bytearray(src[addr])
            pack_into('<Q', data, offset, value)
            changed[addr] = changed[addr+8*M] = seal(data)
            with self.assertRaisesRegex(ValueError, reason):
                c.edits(changed, 'usage')
        src[BASE] = src[BASE][:-1] + b'x'
        with self.assertRaisesRegex(ValueError, 'CRC'):
            c.inspect(src)
        src[BASE] = seal(src[BASE])
        with self.assertRaisesRegex(ValueError, 'DUP mismatch'):
            c.inspect(src)
        src[65536] = b''
        with self.assertRaisesRegex(ValueError, 'short read'):
            c.inspect(src)


if __name__ == '__main__':
    unittest.main()
