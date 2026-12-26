"""Bounded read-only measurement of the paged synthetic partition only."""
from bisect import bisect_right
from struct import pack, unpack_from

if __package__:
    from . import chunk_fixture as c
else:
    import chunk_fixture as c

N, S = c.NODE, 4096
q, key, require = c._q, c._key, c._require


def _items(block, count):
    top = N
    for i in range(count):
        k = 101 + 25*i
        off, size = unpack_from('<II', block, k+17)
        start = 101 + off
        require(start >= 101 + count*25 and start+size == top, 'packing')
        yield key(block, k), block[start:top], k, start
        top = start


def _scan(source):
    def read(pos, size):
        require(0 <= pos <= c.SIZE-size, 'physical range')
        source.seek(pos)
        b = bytes(source.read(size))
        require(len(b) == size, 'short read')
        return b

    s = read(65536, S)
    require(s[:32] == c._crc(s) and s[64:72] == b'_BHRfS_M' and
            q(s, 48) == 65536 and q(s, 112) == c.SIZE and q(s, 136) == 1 and
            s[196:200] == bytes(4) and unpack_from('<5I', s, 144) ==
            (S, N, N, S, 129), 'super geometry')
    chunks = []

    def add(base, item):
        require(len(item) in (80, 112), 'chunk length')
        length, owner, unit, flags, align, width, sector, count, sub = unpack_from(
            '<QQQQIIIHH', item)
        require((owner, unit, align, width, sector, sub) == (2, 65536, 65536, 65536, S, 1)
                and (flags, count) in ((1, 1), (34, 2), (36, 2)) and
                len(item) == 48+32*count and length and not length % S and
                not base % S and base+length <= c.SIZE, 'stripe geometry')
        offsets = []
        for i in range(48, len(item), 32):
            p = q(item, i+8)
            require(q(item, i) == 1 and item[i+16:i+32] == s[267:283] and
                    1048576 <= p <= c.SIZE-length and not p % S, 'stripe bounds')
            offsets.append(p)
        chunks.append((base, base+length, flags, offsets))

    def locate(addr, length, flags):
        for lo, hi, kind, offsets in chunks:
            if kind == flags and lo <= addr <= hi-length:
                return tuple(p+addr-lo for p in offsets)
        raise ValueError('unmapped')

    seen = set()

    def tree(owner, root, parent=None):
        addr, gen, level = root
        require(level in (0, 1) and addr not in seen and len(seen) < 128 and
                not addr % N, 'pointer')
        seen.add(addr)
        pair = locate(addr, N, 34 if owner == 3 else 36)
        b = read(pair[0], N)
        require(b == read(pair[1], N) and b[:32] == c._crc(b), 'DUP or CRC')
        require(b[32:48] == s[32:48] and q(b, 48) == addr and q(b, 88) == owner
                and b[100] == level and 0 < gen <= q(s, 72) and q(b, 80) == gen,
                'header or generation')
        count = unpack_from('<I', b, 96)[0]
        require(0 < count <= (N-101)//(33 if level else 25), 'count')
        if parent:
            require(key(parent[1], parent[2]) == key(b, 101), 'pivot')
        if level:
            for k in range(101, 101+33*count, 33):
                yield from tree(owner, (q(b, k+17), q(b, k+25), 0), (pair, b, k))
        else:
            yield pair, b, parent, count

    def entries(owner, root):
        prev = None
        for pair, b, parent, count in tree(owner, root):
            for name, item, k, start in _items(b, count):
                require(prev is None or name > prev, 'key order')
                prev = name
                yield name, item, (pair, b, parent, k, start)

    require(key(s, 811) == (256, 228, q(s, 820)), 'system key')
    add(q(s, 820), s[828:940])
    records = list(entries(3, (q(s, 88), q(s, 164), 0)))
    chunks.clear()
    require(records[0][:2] == (c.DEV, s[201:299]), 'device')
    for name, item, _ in records[1:]:
        require(name[:2] == (256, 228), 'chunk key')
        if len(item) == 112 and q(item, 24) == 34:
            require(item == s[828:940] and name == key(s, 811), 'system')
        add(name[2], item)
    for ranges in ([(a, b) for a, b, _, _ in chunks],
                   sorted((p, p+b-a) for a, b, _, ps in chunks for p in ps)):
        require(all(x[1] <= y[0] for x, y in zip(ranges, ranges[1:])), 'overlap')
    roots = {}
    for (obj, kind, off), item, _ in entries(1, (q(s, 80), q(s, 72), 0)):
        if kind == 132 and len(item) >= 239:
            roots[obj] = q(item, 176), q(item, 160), item[238]
    def directory(rows, label, kind, dtype):
        matches = [item for (obj, typ, _), item, _ in rows
                   if (obj, typ) == (256, 96) and item[30:] == label]
        require(len(matches) == 1 and matches[0][8] == kind and
                matches[0][25:30] == pack('<HHB', 0, len(label), dtype), 'directory')
        return q(matches[0], 0)

    require(5 in roots and 7 in roots and roots[7][2] == 1, 'checksum depth')
    selected = directory(entries(5, roots[5]), b'@', 132, 2)
    require(selected in roots, 'selected root')
    rows = list(entries(selected, roots[selected]))
    starts, runs, leaves = [], [], set()
    total = end = 0
    for (obj, kind, logical), item, meta in entries(7, roots[7]):
        require((obj, kind) == (2**64-10, 128) and logical >= end and not logical % S
                and item and not len(item) % 4, 'checksum key or range')
        starts.append(logical)
        runs.append((total, item, meta))
        leaves.add(meta[0])
        total += len(item)//4
        end = logical + S*(len(item)//4)
        require(end <= c.SIZE, 'checksum end')
    require(total > 65536 and len(leaves) > 1, 'checksum workload')

    def verify(label, length):
        inode = directory(rows, label, 1, 1)
        sizes = [q(item, 16) for name, item, _ in rows
                 if name == (inode, 1, 0) and len(item) >= 24]
        if length is None:
            require(len(sizes) == 1 and (sizes[0] == 131072 or
                    (8 << 20) <= sizes[0] <= (16 << 20)), 'late size')
            length = sizes[0]
        require(sizes == [length], 'inode size')
        pages, extents = set(), []
        previous = None
        cursor = 0
        for (obj, kind, offset), item, _ in rows:
            if (obj, kind) != (inode, 108):
                continue
            require(offset == cursor and len(item) == 53 and item[16:21] == bytes(4)+bytes([1]),
                    'regular extent')
            addr, disk, skip, size = unpack_from('<4Q', item, 21)
            require(addr and size and not (addr | disk | skip | size) % S and
                    skip+size <= disk and disk == q(item, 8) and cursor+size <= length,
                    'extent bounds')
            physical, = locate(addr, disk, 1)
            for delta in range(0, size, S):
                addr_now = addr+skip+delta
                i = bisect_right(starts, addr_now)-1
                require(i >= 0, 'missing checksum')
                ordinal, checks, meta = runs[i]
                index = (addr_now-starts[i])//S
                pos = physical+skip+delta
                data = read(pos, S)
                if data != previous:
                    digest = c._crc(bytes(32)+data)[:4]
                    previous = data
                require(checks[4*index:4*index+4] == digest,
                        'sector checksum')
                pages.add(meta[0])
                if delta == 0:
                    extents.append((pos, size, ordinal+index))
                last = pos, ordinal+index, meta, data, 4*index
            cursor += size
        require(cursor == length, 'coverage')
        return pages, extents, last

    _, late, last = verify(b'late', None)
    targets = [e for e in late if e[2] >= 65536]
    episode, _, _ = verify(b'episode', 18 << 20)
    require(len(episode) > 1, 'episode crossing')
    require(targets and last[1] >= 65536, f'late ordinal: {[(e[0], e[1], e[2]) for e in late]}')
    summary = dict(tuples=total, leaves=len(leaves), level=roots[7][2],
                   episode_leaves=len(episode), late_extents=tuple(targets),
                   late_last=last[:2])
    return summary, last


def inspect(source):
    """Late extents are (physical byte offset, length, zero-based checksum ordinal)."""
    return _scan(source)[0]


def edits(source, case):
    if case not in ('data', 'pivot', 'generation', 'packing', 'key', 'checksum'):
        raise ValueError('unknown fault')
    pos, _, meta, data, index = _scan(source)[1]
    if case == 'data':
        return ((pos, data, bytes([data[0] ^ 1])+data[1:]),)
    pair, old, parent, k, start = meta
    if case in ('pivot', 'generation'):
        pair, old, k = parent
        at = k + (9 if case == 'pivot' else 25)
        value = q(old, at) - (S if case == 'pivot' else 1)
        require(value > 0 and (case != 'pivot' or k == 101 or value > q(old, at-33)),
                'parent mutation')
        patch = pack('<Q', value)
    elif case == 'packing':
        at = k+21
        patch = pack('<I', unpack_from('<I', old, at)[0]-4)
    else:
        at = k+8 if case == 'key' else start+index
        patch = bytes([old[at] ^ 1])
    changed = old[:at]+patch+old[at+len(patch):]
    new = c._crc(changed)+changed[32:]
    return tuple((p, old, new) for p in pair)
