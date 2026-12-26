"""Read-only observer for the large synthetic Btrfs chunk tree, not a general parser."""
from struct import pack, unpack_from

NODE = 16384
SIZE = 4095730847744
EXPECTED = (16, 2374, 2545883807744)
DEV = (1, 216, 1)


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _step(n):
    for _ in range(8):
        n = (n >> 1) ^ (0x82F63B78 if n & 1 else 0)
    return n


_TABLE = tuple(map(_step, range(256)))


def _crc(data):
    n = 0xffffffff
    for byte in data[32:]:
        n = (n >> 8) ^ _TABLE[(n ^ byte) & 255]
    return pack('<I', n ^ 0xffffffff) + bytes(28)


def _q(data, at):
    return unpack_from('<Q', data, at)[0]


def _key(data, at):
    return unpack_from('<QBQ', data, at)


def _scan(source):
    def read(at, length):
        _require(0 <= at <= SIZE - length, 'read bounds')
        source.seek(at)
        data = bytes(source.read(length))
        _require(len(data) == length and data[:32] == _crc(data), 'short read or CRC')
        return data

    s = read(65536, 4096)
    _require(s[64:72] == b'_BHRfS_M' and _q(s, 48) == 65536 and
             _q(s, 112) == SIZE and _q(s, 136) == 1 and s[196:198] == bytes(2)
             and s[199] == 1 and unpack_from('<5I', s, 144) ==
             (4096, NODE, NODE, 4096, 129), 'super geometry')
    dev = s[201:299]
    fsid = s[32:48]
    _require(unpack_from('<QQ', dev) == (1, SIZE) and dev[82:] == fsid and
             unpack_from('<III', dev, 24) == (4096,)*3, 'device')

    def stripes(item):
        length, owner, unit, flags, align, width, sector, count, sub = unpack_from(
            '<QQQQIIIHH', item)
        _require((owner, unit, align, width, sector, sub) ==
                 (2, 65536, 65536, 65536, 4096, 1) and
                 (flags, count) in ((1, 1), (34, 2), (36, 2)) and
                 len(item) == 48 + 32*count and length and length % 4096 == 0,
                 'stripe geometry')
        offsets = []
        for a in range(48, len(item), 32):
            pos = _q(item, a+8)
            _require(_q(item, a) == 1 and item[a+16:a+32] == dev[66:82] and
                     1048576 <= pos <= SIZE-length and not pos % 4096, 'stripe bounds')
            offsets.append(pos)
        return offsets

    system = s[828:940]
    base = _q(s, 820)
    span = _q(system, 0)
    copies = stripes(system)
    _require(_key(s, 811) == (256, 228, base) and _q(system, 24) == 34 and
             base % NODE == 0 and base+span <= SIZE and
             abs(copies[0]-copies[1]) >= span, 'SYSTEM')
    seen = set()

    def node(addr, generation, level):
        _require(base <= addr <= base+span-NODE and not addr % NODE and
                 addr not in seen, 'tree pointer')
        seen.add(addr)
        pair = tuple(p+addr-base for p in copies)
        data = read(pair[0], NODE)
        _require(data == read(pair[1], NODE), 'DUP mismatch')
        _require(data[32:48] == fsid and _q(data, 48) == addr and
                 0 < generation <= _q(s, 72) and _q(data, 80) == generation and
                 _q(data, 88) == 3 and data[100] == level, 'node header or generation')
        count = unpack_from('<I', data, 96)[0]
        _require(0 < count <= (NODE-101)//(33 if level else 25), 'item count')
        return pair, data, count

    pair, root, leaves = node(_q(s, 88), _q(s, 164), 1)
    _require(leaves == EXPECTED[0], 'leaf count')
    faults = {'separator': (pair, root, 143, _q(root, 143)+4096),
              'generation': (pair, root, 159, _q(root, 159)-1)}
    physical = []
    first = None
    end = chunks = used = systems = 0
    for i in range(leaves):
        a = 101+33*i
        loc, leaf, count = node(_q(root, a+17), _q(root, a+25), 0)
        _require(leaf[64:80] == root[64:80] and _key(root, a) == _key(leaf, 101),
                 'separator or tree ID')
        top = NODE
        for j in range(count):
            k = 101+25*j
            off, size = unpack_from('<II', leaf, k+17)
            b = off+101
            _require(b >= 101+25*count and b+size == top, 'payload bounds')
            top = b
            item = leaf[b:b+size]
            key = _key(leaf, k)
            if i == j == 0:
                _require(key == DEV and item == dev, 'device item or usage')
                faults['usage'] = (loc, leaf, b+16, _q(dev, 16)+4096)
                continue
            _require(key[:2] == (256, 228) and size in (80, 112), 'chunk item')
            logical = key[2]
            length = _q(item, 0)
            _require(end <= logical <= SIZE-length and not logical % 4096, 'logical bounds')
            end = logical+length
            chunks += 1
            if _q(item, 24) == 34:
                _require(logical == base and item == system, 'SYSTEM mapping')
                systems += 1
            for pos in stripes(item):
                physical.append((pos, pos+length))
                used += length
                if size == 80:
                    if not i:
                        first = pos
                    elif first is not None and 'overlap' not in faults:
                        _require(first+length <= SIZE, 'overlap target')
                        faults['overlap'] = (loc, leaf, b+56, first)
    physical.sort()
    _require(all(x[1] <= y[0] for x, y in zip(physical, physical[1:])), 'physical overlap')
    result = leaves, chunks, used
    _require(result == EXPECTED and systems == 1 and used == _q(dev, 16)
             and 'overlap' in faults, 'fixture totals')
    return result, faults


def inspect(source):
    return _scan(source)[0]


def edits(source, case):
    if case not in ('separator', 'generation', 'usage', 'overlap'):
        raise ValueError('unknown fault')
    pair, old, offset, value = _scan(source)[1][case]
    changed = old[:offset] + pack('<Q', value) + old[offset+8:]
    new = _crc(changed) + changed[32:]
    return [(pos, old, new) for pos in pair]
