"""Locate the Linux link fixture by name, not by assumed inode numbers."""
if __package__:
    from . import btrfs_fixture as fs
else:
    import btrfs_fixture as fs


# Expected EFI phase for each contradiction. These are not checksum faults.
FAULTS = {'under': 'disk inode or data', 'over': 'disk inode or data',
          'reserved': 'disk inode or data', 'length': 'disk inode or data',
          'index': 'disk directory', 'name': 'disk directory',
          'type': 'disk directory', 'owner': 'disk directory'}


_NAME = 'é€🌱'.encode('utf-8')
_TARGET = b'../base/' + _NAME
# Offsets relative to the first byte after the inline extent header.
_BAD = {
    'c1': (8, b'\xc2\x9f'),
    'overlong2': (8, b'\xc0\xaf'),
    'overlong3': (10, b'\xe0\x9f\xbf'),
    'overlong4': (13, b'\xf0\x8f\xbf\xbf'),
    'surrogate': (10, b'\xed\xa0\x80'),
    'range': (13, b'\xf4\x90\x80\x80'),
    'slash': (15, b'/'),
    'truncated': (13, b'x\xf0\x9f\x8c'),
    'embedded': (4, b'\0'),
}
_PADDED_BAD = {'sentinel': (7, b'x')}
for prefix, edits in [('compact', _BAD), ('padded', _PADDED_BAD)]:
    FAULTS.update(dict.fromkeys(edits, 'disk inode or data'))
    for field in ('alloc_plus', 'alloc_minus', 'ram'):
        FAULTS[f'{prefix}_{field}'] = 'disk inode or data'


def _inline(data, items, inode, node, *, padded):
    offset, p, n = fs._one((a, p, n) for obj, k, a, p, n in items
                           if (obj, k) == (inode, 108))
    target = b'usr/lib' if padded else _TARGET
    payload = target + (b'\0' if padded else b'')
    stored = len(payload)
    fs._require(int.from_bytes(data[node+16:node+24], 'little') == len(target)
                and int.from_bytes(data[node+24:node+32], 'little') == stored
                and offset == 0 and n == 21 + len(payload)
                and int.from_bytes(data[p+8:p+16], 'little') == len(payload)
                and not any(data[p+16:p+21]) and data[p+21:p+n] == payload,
                'inline symlink')
    prefix, edits = ('padded', _PADDED_BAD) if padded else ('compact', _BAD)
    faults = {
        prefix + '_alloc_plus': (node, node+24, 8, stored+1),
        prefix + '_alloc_minus': (node, node+24, 8, stored-1),
        prefix + '_ram': (p, p+8, 8, stored-1 if padded else stored+1),
    }
    for key, (at, value) in edits.items():
        faults[key] = (p, p+21+at, len(value), int.from_bytes(value, 'little'))
    return faults


def _hash(name):
    value = 0xfffffffe
    for byte in name:
        value ^= byte
        for _ in range(8):
            value = (value >> 1) ^ (0x82f63b78 if value & 1 else 0)
    return value


def _identity(u, node, count, mode, owner):
    # These are the post-write Btrfs inode fields, not the staging metadata.
    fs._require(u(node+40, 4) == count and u(node+52, 4) == mode, 'link inode')
    fs._require((u(node+44, 4), u(node+48, 4)) == owner, 'link ownership')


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

    def group(paths, mode, tag=1, owner=(0, 0)):
        records = [entry(*path, tag) for path in paths]
        inode = fs._one(set(row[0] for row in records))
        node = fs._one(p for obj, k, a, p, n in items if (obj, k, a, n) == (inode, 1, 0, 160))
        _identity(u, node, len(paths), mode, owner)
        names = refs(inode)
        fs._require(set(names) == set(paths), 'reference set')
        for path, (_, index, _, _) in zip(paths, records):
            fs._require(u(names[path][1]) == index, 'back index')
        return inode, node, [names[path] for path in paths], records

    base = group(((256, b'base'),), 0o40770, tag=2)[0]
    other = group(((256, b'other'),), 0o40775, tag=2, owner=(0, 81))[0]
    sbin = group(((256, b'sbin'),), 0o40755, tag=2)[0]
    ino, node, names, records = group(((base, b'source'), (base, b'again'),
                                      (other, b'borrowed')), 0o100660, owner=(1000, 100))
    copy, distinct, _, _ = group(((256, b'distinct'),), 0o100664, owner=(70000, 80000))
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
    regular, file_node, _, _ = group(((base, _NAME),), 0o100640)
    link, link_node, _, _ = group(((other, b'utf8'),), 0o120777, 7, owner=(1001, 1002))
    lib, lib_node, _, _ = group(((256, b'lib'),), 0o120777, 7)
    fs._require(len({ino, copy, init, empty, regular, link, lib}) == 7
                and u(file_node+16) == 64,
                'separate UTF-8 file')
    targets.update(_inline(data, items, link, link_node, padded=False))
    targets.update(_inline(data, items, lib, lib_node, padded=True))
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
