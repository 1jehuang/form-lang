"""Test-only offsets for disposable mkfs fixtures, not a loader."""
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


def _metadata(partition, siblings=False):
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
    if siblings:
        _require(u(s+48) == s and u(s+72) and u(s+128) == 6 and not u(s+198, 2)
                 and not u(s+188) & 2, 'top-level default')
    else:
        _require(u(s+188) & 0x12 == 0x12, 'default and Zstd features')

    sys = s+811
    array_size = u(s+160, 4)
    _require(array_size in (97, 129) and b[sys+8] == 228, 'system array')
    dup = array_size == 129
    if siblings:
        _require(dup and u(sys) == 256, 'expected DUP')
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

    def block(addr, owner, generation, level, label):
        copies = physical(addr, 16384, 2 if owner == 3 else 4)
        off = copies[0]
        for pos in copies:
            check(pos, 16384)
            _require(b[pos:pos+16384] == b[off:off+16384], 'divergent metadata')
        if siblings:
            _require(all(abs(pos-old) >= 16384 for pos in copies
                         for pair in locations.values() for old in pair), 'leaf overlap')
        locations[label] = (off, copies[1] if dup else 0)
        count = u(off+96, 4)
        _require(u(off+48) == addr and u(off+88) == owner and b[off+100] == level
                 and count <= (493 if level else 651), 'block header')
        if siblings:
            _require(all(pos+16384 <= sb or pos >= sb+4096 for pos in copies
                         for sb in (s, 64 << 20)), "super overlap")
            _require(b[off+32:off+48] == b[s+32:s+48] and not any(b[off+4:off+32])
                     and u(off+80) == generation and 0 < generation <= u(s+72), 'stale leaf')
        return off, count

    def leaf(addr, owner, generation=None, *, pages=None):
        label = owner if pages is None else (owner, addr)
        off, count = block(addr, owner, generation, 0, label)
        end = 16384-101
        items = []
        for i in range(count):
            obj, kind, key, rel, size = unpack_from('<QBQII', b, off+101+i*25)
            _require(count*25 <= rel <= 16384-101-size, 'item bounds')
            if siblings:
                _require(rel+size == end, 'item packing')
                _require(not items or items[-1][:3] < (obj, kind, key), 'key order')
                end = rel
            if pages is not None:
                pages[off+101+rel] = (*locations[label], off+101+i*25)
            items.append((obj, kind, key, off+101+rel, size))
        return items

    system = chunk(u(sys+9), sys+17, array_size-17)
    chunks = [system]
    mapping = leaf(u(s+88), 3, u(s+164))
    if siblings:
        _require(all(obj == 256 for obj, t, *_ in mapping if t == 228), 'chunk key')
    chunks = [chunk(key, p, n) for _, t, key, p, n in mapping if t == 228]
    _require([c for c in chunks if c[3] == 2] == [system], 'system mapping')
    spans = sorted((base, base+length) for _, length, bases, _ in chunks for base in bases)
    _require(all(a[1] <= z[0] for a, z in zip(spans, spans[1:])), 'physical overlap')
    if siblings:
        logical = sorted((a, a+n) for a, n, _, _ in chunks)
        _require(all(z <= 1 << 64 for _, z in logical)
                 and all(a[1] <= z[0] for a, z in zip(logical, logical[1:])), 'logical overlap')
    roots = leaf(u(s+80), 1, u(s+72))

    def tree(owner, *, pages=None):
        # Only the punched-data fixture opts into its one index level. The
        # original mutation families still require a single metadata leaf.
        if pages is not None:
            _require(siblings and owner == 256 and not pages, 'page inventory')
        key, p, n = _one((key, p, n) for obj, t, key, p, n in roots
                         if obj == owner and t == 132 and n >= 239)
        if siblings:
            _require(key == 0 and n == 439 and u(p+168) == 256
                     and b[p+238] <= (1 if pages is not None else 0)
                     and u(p+160) == u(p+239), 'root item')
        if pages is None or not b[p+238]:
            return leaf(u(p+176), owner, u(p+160), pages=pages)
        off, count = block(u(p+176), owner, u(p+160), 1, owner)
        _require(1 <= count <= 8, 'compact tree depth')
        items = []
        for j in range(count):
            q = off+101+33*j
            sep = u(q), b[q+8], u(q+9)
            _require(u(q+25) <= u(p+160), 'future child')
            child = leaf(u(q+17), owner, u(q+25), pages=pages)
            _require(child and child[0][:3] == sep and (not items or items[-1][:3] < sep),
                     'indexed leaf range')
            items.extend(child)
        return items

    return u, roots, tree, locations, physical


def _locate(partition, repairing):
    b = partition
    s = 65536
    u, roots, tree, locations, physical = _metadata(b)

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


def _siblings(buf, indexed):
    u, roots, tree, locations, _ = _metadata(buf, siblings=True)
    directory = tree(5)

    def record(items, key, size):
        return _one(p for a, t, k, p, n in items if (a, t, k) == key and n == size)

    default = record(roots, (6, 84, 2378154706), 37)
    _require(u(default) == 5 and buf[default+8] == 132
             and u(default+9) == (1 << 64)-1
             and buf[default+25:default+37] == b'\0\0\x07\0\x02default', 'default')
    # Fixed Btrfs name hashes. Directory order can vary.
    names = ((b'@', 512897553), (b'@home', 1092427080), (b'@log', 2470213639))
    _require(sum(t in (144, 156) for _, t, *_ in roots) == 6, 'reference count')
    _require(sum(t in (84, 96) and n >= 30 and buf[p+8] == 132
                 for _, t, _, p, n in directory) == 6, 'directory count')
    targets = {}
    ids = {}
    for name, hashed in names:
        size = 30+len(name)
        item = record(directory, (256, 84, hashed), size)
        child = u(item)
        _require(256 <= child <= 258 and child not in ids.values(), 'child id')
        ids[name] = child
        tree(child, pages={} if indexed and name == b'@' else None)
        ref = record(roots, (5, 156, child), 18+len(name))
        back = record(roots, (child, 144, 5), 18+len(name))
        seq = u(ref+8)
        _require(seq >= 2, 'sequence')
        for p in (ref, back):
            _require(unpack_from('<QQH', buf, p) == (256, seq, len(name))
                     and buf[p+18:p+18+len(name)] == name, 'root reference')
        index = record(directory, (256, 96, seq), size)
        _require(buf[item:item+size] == buf[index:index+size]
                 and unpack_from('<QBQ', buf, item) == (child, 132, 0)
                 and unpack_from('<HHB', buf, item+25) == (0, len(name), 2)
                 and buf[item+30:item+size] == name, 'directory entry')
        if name == b'@':
            targets.update(back=(1, back+8), name=(5, item+30), index=(5, index))
        if name == b'@log':
            targets['sibling'] = (1, ref+8)

    return ids, locations, targets


def subvolume_ids(buf: bytes) -> dict[bytes, int]:
    """Recover names, not an assumed creation order, from the punched fixture."""
    _require(type(buf) is bytes, 'immutable image')
    return _siblings(buf, True)[0]


def damage_sibling(buf: bytearray, kind: str) -> None:
    """Flip one field in both copies of a fresh three-subvolume mkfs image."""
    _require(type(buf) is bytearray and kind in ('back', 'name', 'index', 'sibling'),
             'selection')
    _, locations, targets = _siblings(buf, False)
    owner, pos = targets[kind]
    first, second = locations[owner]
    buf[pos] ^= 1
    repair_leaf(buf, first)
    buf[second:second+16384] = buf[first:first+16384]
