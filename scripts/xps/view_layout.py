"""Semantic contradictions for disposable view_files sibling leaves only."""
if __package__:
    from . import btrfs_fixture as fs
    from .link_layout import _hash
else:
    import btrfs_fixture as fs
    from link_layout import _hash


FAULTS = dict.fromkeys(('home-links', 'log-ref', 'home-name', 'log-tag', 'home-owner'),
                       'disk archive')


def _layout(data):
    u, _, tree, locations, _ = fs._metadata(data, True)
    top = tree(5)

    def entry(items, parent, name, tag, kind=1):
        size = 30 + len(name)
        ordinal, index = fs._one((a, p) for obj, k, a, p, n in items
                                 if (obj, k, n) == (parent, 96, size)
                                 and data[p+30:p+n] == name)
        hashed = fs._one(p for obj, k, a, p, n in items
                         if (obj, k, a, n) == (parent, 84, _hash(name), size))
        fs._require(data[index:index+size] == data[hashed:hashed+size]
                    and data[index+8] == kind and not u(index+9) and ordinal >= 2
                    and not u(index+25, 2) and u(index+27, 2) == len(name)
                    and data[index+29] == tag, 'directory pair')
        return u(index), ordinal, index, hashed

    base, home, log = (entry(top, 256, name, 2, 132)[0]
                       for name in (b'@', b'@home', b'@log'))
    fs._require(min(base, home, log) >= 256 and len({base, home, log}) == 3, 'views')

    def sibling(owner, length):
        items = tree(owner)

        def child(parent, name, directory=True):
            ino, ordinal, index, hashed = entry(items, parent, name, 2 if directory else 1)
            node = fs._one(p for obj, k, a, p, n in items
                           if (obj, k, a, n) == (ino, 1, 0, 160))
            fs._require(ino > 256 and u(node+40, 4) == 1 and
                        u(node+52, 4) == (0o40755 if directory else 0o100640), 'child inode')
            back, ref, size = fs._one((a, p, n) for obj, k, a, p, n in items
                                      if (obj, k) == (ino, 12))
            fs._require(back == parent and size == 10+len(name) and u(ref) == ordinal
                        and u(ref+8, 2) == len(name) and data[ref+10:ref+size] == name,
                        'child reference')
            return ino, node, ref, index, hashed

        branch = child(256, b'branch')[0]
        empty = child(256, b'empty')[1]
        _, node, ref, index, hashed = child(branch, b'value', False)
        fs._require(not u(empty+16) and u(node+16) == length, 'view sizes')
        return node, ref, index, hashed

    node, _, index, _ = sibling(home, 64*1025)
    _, ref, _, hashed = sibling(log, 64*2049)
    # Contradict the selected root item only in its leaf header, not the root scan.
    return locations, {'home-links': (home, node+40, 4, 2),
                       'log-ref': (log, ref, 8, u(ref)+1),
                       'home-name': (home, index+30, 1, ord('V')),
                       'log-tag': (log, hashed+29, 1, 2),
                       'home-owner': (home, locations[home][0]+88, 8, log)}


def inspect(data):
    _layout(data)


def damage(data, fault):
    fs._require(type(data) is bytearray and fault in FAULTS, 'selection')
    locations, targets = _layout(data)
    owner, offset, width, value = targets[fault]
    primary, mirror = locations[owner]
    data[offset:offset+width] = value.to_bytes(width, 'little')
    fs.repair_leaf(data, primary)
    data[mirror:mirror+16384] = data[primary:primary+16384]
