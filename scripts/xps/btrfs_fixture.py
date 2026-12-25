"""Test-only offsets for disposable single-leaf mkfs fixtures, not a loader."""
from dataclasses import dataclass
from struct import unpack_from


@dataclass(frozen=True)
class Location:
    root: int
    default_id: int
    default_leaf: int
    frame: int
    length: int
    checksum: int
    checksum_leaf: int
    last_checksum: int
    chunk_leaf: int
    chunk_mirror: int
    default_mirror: int
    checksum_mirror: int


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _crc(data):
    crc = 0xffffffff
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ (0x82f63b78 if crc & 1 else 0)
    return (crc ^ 0xffffffff).to_bytes(4, 'little')


def repair_leaf(buf: bytearray, offset: int):
    _require(0 <= offset <= len(buf) - 16384, 'leaf bounds')
    buf[offset:offset+4] = _crc(buf[offset+32:offset+16384])


def _one(items):
    values = list(items)
    _require(len(values) == 1, 'expected one match')
    return values[0]


def locate(partition: bytes) -> Location:
    return _locate(partition, None)


def repair_sector(buf: bytearray, loc: Location, last: bool = False) -> None:
    """Revalidate metadata and every other sector before writing either CRC."""
    _require(type(last) is bool and type(loc) is Location, "selection")
    actual = _locate(buf, last)
    _require(actual == loc, "location mismatch")
    pos = actual.frame + (actual.length - 4096 if last else 0)
    dest = actual.last_checksum if last else actual.checksum
    buf[dest:dest+4] = _crc(buf[pos:pos+4096])
    repair_leaf(buf, actual.checksum_leaf)
    if actual.checksum_mirror:
        src, dst = actual.checksum_leaf, actual.checksum_mirror
        buf[dst:dst+16384] = buf[src:src+16384]


def _locate(partition, repairing):
    b = partition
    s = 65536

    def u(p, size=8):
        return int.from_bytes(b[p:p+size], 'little')

    def check(p, size):
        _require(b[p:p+4] == _crc(b[p+32:p+size]), 'metadata CRC')

    _require(len(b) == 256 << 20 and b[s+64:s+72] == b'_BHRfS_M', 'partition')
    check(s, 4096)
    _require(u(s+112) == len(b) and u(s+136) == 1 and u(s+144, 4) == 4096
             and u(s+148, 4) == 16384 and u(s+196, 4) == 0, 'geometry')
    _require(u(s+188) & 0x12 == 0x12, 'default and Zstd features')

    sys = s+811
    array_size = u(s+160, 4)
    _require(array_size in (97, 129) and b[sys+8] == 228, 'system array')
    dup = array_size == 129
    device = b[s+267:s+283]
    _require(u(s+201) == 1, 'device id')

    def chunk(start, p, size):
        kind = u(p+24)
        count = 2 if dup and kind != 1 else 1
        _require(kind in ((1, 34, 36) if dup else (1, 2, 4))
                 and size == 48+32*count and u(p+44, 2) == count, 'stripe profile')
        length = u(p)
        _require(length and not (length | start) % 4096, 'chunk geometry')
        bases = []
        for stripe in range(p+48, p+size, 32):
            _require(u(stripe) == 1 and b[stripe+16:stripe+32] == device, 'foreign stripe')
            base = u(stripe+8)
            _require(base and not base % 4096 and base+length <= len(b), 'stripe bounds')
            bases.append(base)
        _require(count == 1 or abs(bases[0]-bases[1]) >= length, 'stripe overlap')
        return start, length, bases, kind & 7

    def physical(addr, size, kind):
        start, bases = _one((start, bases) for start, length, bases, typ in chunks
                            if typ == kind and start <= addr <= start + length - size)
        _require(not addr % 4096, 'physical alignment')
        return tuple(base+addr-start for base in bases)

    locations = {}

    def leaf(addr, owner):
        copies = physical(addr, 16384, 2 if owner == 3 else 4)
        off = copies[0]
        for pos in copies:
            check(pos, 16384)
            _require(b[pos:pos+16384] == b[off:off+16384], 'divergent metadata')
        locations[owner] = (off, copies[1] if dup else 0)
        count = u(off+96, 4)
        _require(u(off+48) == addr and u(off+88) == owner and b[off+100] == 0
                 and count <= 651, 'leaf header')
        items = []
        for i in range(count):
            obj, kind, key, rel, size = unpack_from('<QBQII', b, off+101+i*25)
            _require(count*25 <= rel <= 16384-101-size, 'item bounds')
            items.append((obj, kind, key, off+101+rel, size))
        return items

    system = chunk(u(sys+9), sys+17, array_size-17)
    chunks = [system]
    chunks = [chunk(key, p, n) for _, t, key, p, n in leaf(u(s+88), 3) if t == 228]
    _require([c for c in chunks if c[3] == 2] == [system], 'system mapping')
    spans = sorted((base, base+length) for _, length, bases, _ in chunks for base in bases)
    _require(all(a[1] <= z[0] for a, z in zip(spans, spans[1:])), 'physical overlap')
    roots = leaf(u(s+80), 1)

    def tree_addr(owner):
        return _one(u(p+176) for obj, t, _, p, n in roots
                         if obj == owner and t == 132 and n >= 239)

    def tree(owner):
        return leaf(tree_addr(owner), owner)

    def entry(items, directory, name, target):
        return _one(p for obj, t, _, p, n in items if obj == directory and t == 84
                    and n == 30+len(name) and b[p+8] == target
                    and u(p+27, 2) == len(name) and b[p+30:p+n] == name)

    default = entry(roots, u(s+128), b'default', 132)
    root = u(default)
    _require(root >= 256 and root == u(entry(tree(5), 256, b'@', 132)), 'wrong default')
    files = tree(root)
    inode = u(entry(files, 256, b'initrd', 1))
    extent = _one(p for obj, t, key, p, n in files
                  if (obj, t, key, n) == (inode, 108, 0, 53))
    _require(b[extent+16:extent+21] == bytes([3, 0, 0, 0, 1])
             and u(extent+37) == 0, 'expected regular Zstd extent')
    addr, length = unpack_from('<QQ', b, extent+21)
    _require(0 < length <= 131072 and not length % 4096, 'disk length')
    frame, = physical(addr, length, 1)
    _require(b[frame:frame+4] == bytes.fromhex('28b52ffd'), 'Zstd magic')
    sums = tree(7)
    offsets = []
    skip = None if repairing is None else (length-4096 if repairing else 0)
    for i in range(0, length, 4096):
        sector = addr+i
        crc = _one(p+(sector-start)//1024 for obj, t, start, p, n in sums
                   if obj == (1 << 64)-10 and t == 128 and start % 4096 == 0 and n % 4 == 0
                   and start <= sector <= start+n*1024-4096)
        offsets.append(crc)
        if i != skip:
            _require(b[crc:crc+4] == _crc(b[frame+i:frame+i+4096]), 'data CRC')
    return Location(root, default, locations[1][0], frame, length,
                    offsets[0], locations[7][0], offsets[-1],
                    *locations[3], locations[1][1], locations[7][1])
