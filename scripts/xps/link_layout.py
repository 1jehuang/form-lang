"""Locate the Linux hard-link fixture by name, not by assumed inode numbers."""
if __package__:
    from . import btrfs_fixture as fs
else:
    import btrfs_fixture as fs


# Expected EFI phase for each contradiction. These are not checksum faults.
FAULTS = {'under': 'disk inode or data', 'over': 'disk inode or data',
          'reserved': 'disk inode or data', 'length': 'disk inode or data',
          'index': 'disk directory', 'name': 'disk directory',
          'type': 'disk directory', 'owner': 'disk directory'}


def _hash(name):
    value = 0xfffffffe
    for byte in name:
        value ^= byte
        for _ in range(8):
            value = (value >> 1) ^ (0x82f63b78 if value & 1 else 0)
    return value


def _layout(data):
    u, _, tree, _, _ = fs._metadata(data, True)
    pages = {}
    items = tree(256, pages=pages)

    def entry(parent, name, tag=1):
        index, row = fs._one((a, p) for obj, k, a, p, n in items
                             if (obj, k, n) == (parent, 96, 30+len(name))
                             and data[p+30:p+n] == name)
        hashed = fs._one(p for obj, k, a, p, n in items
                         if (obj, k, a, n) == (parent, 84, _hash(name), 30+len(name)))
        size = 30 + len(name)
        fs._require(data[hashed:hashed+size] == data[row:row+size] and u(row+8, 1) == 1
                    and not u(row+9) and not u(row+25, 2) and u(row+27, 2) == len(name)
                    and index >= 2 and data[row+29] == tag, 'directory pair')
        return u(row), index, hashed, row

    def refs(inode):
        out = {}
        for obj, kind, parent, p, n in items:
            if (obj, kind) != (inode, 12):
                continue
            pos = p
            while pos < p+n:
                fs._require(pos+10 < p+n and u(pos) >= 2, 'bad inode reference')
                size = u(pos+8, 2)
                fs._require(1 <= size <= 255 and pos+10+size <= p+n, 'packed name length')
                key = parent, bytes(data[pos+10:pos+10+size])
                fs._require(key not in out, 'repeated name')
                out[key] = (p, pos)
                pos += 10+size
        return out

    def group(paths, mode):
        records = [entry(*path) for path in paths]
        inode = fs._one(set(row[0] for row in records))
        node = fs._one(p for obj, k, a, p, n in items if (obj, k, a, n) == (inode, 1, 0, 160))
        fs._require(u(node+40, 4) == len(paths) and u(node+52, 4) == mode, 'link inode')
        names = refs(inode)
        fs._require(set(names) == set(paths), 'reference set')
        for path, (_, index, _, _) in zip(paths, records):
            fs._require(u(names[path][1]) == index, 'back index')
        return inode, node, [names[path] for path in paths], records

    base, other, sbin = (entry(256, name, 2)[0] for name in (b'base', b'other', b'sbin'))
    ino, node, names, records = group(((base, b'source'), (base, b'again'),
                                      (other, b'borrowed')), 0o100640)
    copy, distinct, _, _ = group(((256, b'distinct'),), 0o100640)
    init, script, _, _ = group(((sbin, b'init'), (sbin, b'first')), 0o100755)
    empty, zero, _, _ = group(((256, b'plain'), (other, b'empty')), 0o100644)
    fs._require(len({ino, copy, init, empty}) == 4 and u(node+16) == u(distinct+16) == 65536
                and u(script+16) and not u(zero+16), 'link groups')
    (p, first), (q, second), (cross, _) = names
    fs._require(p == first == q and second == p+16 and p != cross, 'expected packed references')
    _, _, hashed, index = records[2]
    targets = {'under': (node, node+40, 4, 2), 'over': (node, node+40, 4, 4),
               'reserved': (p, second, 8, 1), 'length': (p, second+8, 2, 6),
               'index': (p, second, 8, u(first)), 'name': (p, second+10, 1, ord('A')),
               'type': (hashed, hashed+29, 1, 2), 'owner': (index, index, 8, copy)}
    return pages, targets


def inspect(data):
    _layout(data)


def damage(data, fault):
    fs._require(type(data) is bytearray and fault in FAULTS, 'selection')
    pages, targets = _layout(data)
    item, field, size, value = targets[fault]
    first, second, _ = pages[item]
    data[field:field+size] = value.to_bytes(size, 'little')
    fs.repair_leaf(data, first)
    data[second:second+16384] = data[first:first+16384]
