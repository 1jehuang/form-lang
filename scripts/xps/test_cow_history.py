"""Sparse inert frames. Stub only the already validated active namespace."""
from struct import pack, pack_into
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_history as h
else:
    import cow_history as h

m, c = h.media, h.cow
DB = b'd' * 24576
JOURNAL = b'j' * 16928
FSID = b'f' * 16


class Frames(dict):
    def __getitem__(self, key):
        for base, data in self.items():
            if base <= key.start and key.stop <= base + len(data):
                return data[key.start-base:key.stop-base]
        raise AssertionError(key)

    def leaf(self, addr, epoch, owner, items, fsid=FSID):
        block = bytearray(m.LEAF)
        pack_into('<16sQ24xQQI', block, 32, fsid, addr, epoch, owner, len(items))
        end = m.LEAF
        for i, (key, item) in enumerate(sorted(items.items())):
            end -= len(item)
            block[end:end+len(item)] = item
            pack_into('<QBQII', block, 101+25*i, *key, end-101, len(item))
        pack_into('<I', block, 0, m.crc32c(block[32:]))
        for stripe in m._STRIPES:
            self[addr+stripe] = bytes(block)


def fixture(fault):
    image = Frames()
    sb = bytearray(m.PAGE)
    live = c.END - c.LIMIT
    image[live] = DB
    old = live if fault == 'alias' else c.BASE
    data = (b'x' * len(DB) if fault == 'database' else DB) + JOURNAL
    data += (b'x' if fault == 'padding' else b'\0') * 3552
    image[old] = data
    sums = b''.join(pack('<I', m.crc32c(data[i:i+4096])) for i in range(0, len(data), 4096))
    if fault == 'crc':
        image[old] = data[:24576] + b'!' + data[24577:]
    for epoch, pos in ((9, 3363), (10, 2859)):
        prior = epoch == 9
        slots = list(m._SLOTS[12:21])
        for j, i in enumerate(c.ROWS):
            slots[i] = m._SLOTS[j + (6 if prior else 0)]
        root = {}
        for i, owner in enumerate(c.OWNERS[1:], 1):
            gen = epoch if i in c.ROWS else 6
            root[owner, 132, 0] = pack('<160xQ8xQ255x', gen, slots[i])
            items = {}
            if owner == 5:
                items[256, 1, 0] = pack('<52xI104x', 0o40755)
                items[257, 1, 0] = pack('<16xQQ20xI104x', 33, 33, 0o100644)
                items[257, 108, 0] = pack('<QQ5x', gen, 33) + b'm'*33
                files = [(old, 24576, 24576), (old+24576, 16928, 20480)] if prior else [(live, 24576, 24576)]
                for ino, (base, size, length) in enumerate(files, 258):
                    items[ino, 1, 0] = pack('<16xQQ20xI104x', size, length, 0o100644)
                    items[ino, 108, 0] = pack('<QQIB4Q', gen, length, 0, 1, base, length, 0, length)
            if owner == 7 and prior:
                items[(1 << 64)-10, 128, old] = sums
            bad = prior and owner == 5
            image.leaf(slots[i], gen-int(bad and fault == 'epoch'), owner, items,
                       b'z'*16 if bad and fault == 'fsid' else FSID)
        image.leaf(slots[0], epoch, 1, root)
        for j, i in enumerate((0, None, 1, 2, 4, 5)):
            if i is not None:
                pack_into('<QQ', sb, pos+16*j, slots[i], 6 if i == 4 else epoch)
        pack_into('<3Q', sb, pos+96, m.SIZE, 10*m.LEAF+24576+(20480 if prior else 0), 1)
    if fault == 'duplicate':
        pack_into('<Q', sb, 3035, 9)
    if fault == 'accounting':
        sb[3363+104] ^= 1
    if fault == 'pointer':
        sb[3363+48] ^= 1
    pack_into('<I', sb, 0, m.crc32c(sb[32:]))
    image[m.PRIMARY] = bytes(sb)
    with patch.object(m, 'inspect', return_value=m.Snapshot(FSID, 10, tuple(slots))), \
            patch.object(c, 'sectors', return_value=((live, 24576, 258, 24576),)):
        return h.checkpoint(image)


class HistoryTests(unittest.TestCase):
    def test_wrap(self):
        self.assertEqual(fixture(None), (DB, JOURNAL))

    def test_reject(self):
        for fault, reason in [('duplicate', 'ambiguous'), ('pointer', 'backup root'),
                              ('accounting', 'accounting'), ('epoch', 'unbound'),
                              ('fsid', 'unbound'), ('alias', 'placement'), ('crc', 'CRC'),
                              ('padding', 'padding'), ('database', 'database changed')]:
            with self.subTest(fault=fault), self.assertRaisesRegex(ValueError, reason):
                fixture(fault)

    def test_namespace(self):
        with self.assertRaisesRegex(ValueError, 'designated'):
            h.checkpoint(b'')
