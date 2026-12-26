"""Targeted compact Btrfs punch fixture checks, not a general filesystem verifier."""
if __package__:
    from . import btrfs_fixture as fs
else:
    import btrfs_fixture as fs

# File offset, length and extent type. Missing ranges are implicit holes.
ROWS = {
    b's-all': (),
    b's-end': ((0, 16384, 1),),
    b's-head': ((8192, 24576, 1),),
    b's-mid': ((0, 8192, 1), (16384, 16384, 1)),
    b's-keep': ((0, 4096, 1), (4096, 8192, 2), (12288, 20480, 1)),
}


def _decode(blob):
    u, _, tree, _, physical = fs._metadata(blob, True)
    pages = {}
    items = tree(256, pages=pages)
    copies = {(off, mirror) for off, mirror, _ in pages.values()}
    fs._require(copies and all(m for _, m in copies), 'missing DUP')
    ids = {}
    for ino, typ, parent, p, size in items:
        if typ != 12 or parent != 256:
            continue
        end = p + size
        while p < end:
            fs._require(end - p >= 10, 'short inode ref')
            length = u(p+8, 2)
            p += 10
            fs._require(0 < length <= end-p, 'inode ref length')
            name = bytes(blob[p:p+length])
            if name in ROWS:
                fs._require(name not in ids and ino not in ids.values(), 'duplicate target')
                ids[name] = ino
            p += length
    fs._require(ids.keys() == ROWS.keys(), 'missing punch target')
    faults = {}
    spans = []
    for name, expected in ROWS.items():
        ino = ids[name]
        key, inode, size = fs._one((k, p, n) for i, t, k, p, n in items
                                   if i == ino and t == 1)
        charge = sum(length for _, length, _ in expected)
        fs._require(key == 0 and size == 160 and u(inode+16) == 32768
                    and u(inode+24) == charge and u(inode+44) == 0
                    and u(inode+52, 4) == 0o100644, 'punch inode')
        if name == b's-all':
            faults['due'] = inode+24, 4096
        if name == b's-mid':
            faults['under'] = inode+24, charge-4096
        rows = [(k, p, n) for i, t, k, p, n in items if i == ino and t == 108]
        fs._require(len(rows) == len(expected), 'extent count')
        backing = None
        for (key, p, n), (start, length, typ) in zip(rows, expected):
            fs._require(n == 53 and key == start and u(p+45) == length
                        and u(p+20, 1) == typ, 'extent shape')
            disk, allocated = u(p+21), u(p+29)
            fs._require(disk and allocated and not allocated % 4096, 'extent backing')
            pos, = physical(disk, allocated, 1)
            if typ == 2:
                fs._require(u(p+8) == allocated == length and not u(p+16, 4)
                            and not u(p+37), 'preallocation')
                faults['short'] = p+45, length-1
                faults['backing'] = p+21, 0
            else:
                fs._require(u(p+8) == 32768 and u(p+16, 4) == 3 and u(p+37) == start
                            and blob[pos:pos+4] == b'\x28\xb5\x2f\xfd', 'Zstd side')
                if name == b's-head':
                    faults['data'] = pos, None
                if name == b's-mid' and start:
                    # Offset component of the packed leaf item key.
                    faults['overlap'] = pages[p][2]+9, 4096
                if backing is not None:
                    fs._require(backing == (disk, allocated), 'split backing')
                    continue
                backing = disk, allocated
            spans.append((disk, disk+allocated))
    spans.sort()
    fs._require(all(a[1] <= b[0] for a, b in zip(spans, spans[1:])), 'shared sectors')
    return copies, faults


def inspect(blob: bytes) -> None:
    _decode(blob)


def damage(buf: bytearray, kind: str) -> None:
    copies, faults = _decode(buf)
    if kind not in faults:
        raise ValueError('unknown punch fault')
    pos, value = faults[kind]
    if kind == 'data':
        buf[pos] ^= 1
        return
    leaf, mirror = fs._one(pair for pair in copies if pair[0]+101 <= pos <= pair[0]+16384-8)
    for base in (leaf, mirror):
        offset = base + (pos - leaf)
        buf[offset:offset+8] = value.to_bytes(8, 'little')
        fs.repair_leaf(buf, base)
