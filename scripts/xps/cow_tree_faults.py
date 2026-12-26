"""Single semantic faults for the populated private tree, never on-disk edits."""
from struct import pack, unpack_from

if __package__:
    from . import cow_media, cow_tree
else:
    import cow_media, cow_tree


CASES = ('directory-size', 'directory-allocation', 'entry-type', 'link-nul',
         'link-mode', 'ref-index', 'index-name')


def _require(ok):
    if not ok:
        raise ValueError('expected populated tree')


def _items(block):
    count, = unpack_from('<I', block, 96)
    end = len(block)
    previous = ()
    for i in range(count):
        header = 101 + 25*i
        _require(header + 25 <= end)
        owner, kind, offset, pos, length = unpack_from('<QBQII', block, header)
        key = owner, kind, offset
        start = 101 + pos
        _require(previous < key and 101 + count*25 <= start < end == start + length)
        yield key, memoryview(block)[start:end]
        previous, end = key, start


def _targets(block):
    items = dict(_items(block))
    refs = {}
    for (owner, kind, parent), body in items.items():
        if kind == 12:
            key = parent, bytes(body[10:])
            _require(key not in refs and body[8:10] == pack('<H', len(key[1])))
            refs[key] = owner, body

    def child(parent, name, dtype, size):
        owner, ref = refs[parent, name]
        index, = unpack_from('<Q', ref)
        entry = items[parent, 96, index]
        hashed, = [v for (p, k, _), v in items.items()
                   if p == parent and k == 84 and v[30:] == name]
        _require(entry == hashed and entry[:17] == pack('<QBQ', owner, 1, 0)
                 and entry[25:] == pack('<HHB', 0, len(name), dtype) + name)
        inode = items[owner, 1, 0]
        mode = {1: 0o100644, 2: 0o40755, 7: 0o120777}[dtype]
        _require(len(inode) == 160 and inode[52:56] == pack('<I', mode)
                 and inode[16:32] == pack('<QQ', size, 0 if dtype == 2 else size))
        if dtype == 2:
            return owner
        extent = items[owner, 108, 0]
        _require(len(extent) == 21 + size and extent[8:21] == pack('<Q5x', size))
        return extent[21:], inode, ref, entry, hashed

    _require(len(items) == 38 and len(refs) == 9 and refs[256, b'..'][0] == 256)
    profile = child(256, b'profile', 2, 36)
    run = child(256, b'run', 2, 20)
    cache = child(profile, b'cache', 2, 10)
    child(run, b'empty', 2, 0)
    token, _, ref, entry, hashed = child(cache, b'value', 1, 33)
    _require(child(run, b'value', 1, 8)[0] == b'sibling\n')
    _require(child(profile, b'answer', 1, 91)[0] == cow_tree.answer(bytes(token)))
    link, inode, *_ = child(profile, b'current', 7, 11)
    _require(link == b'cache/value')
    directory = items[cache, 1, 0]
    # Each edit is (body, byte offset, replacement byte). Keep all keys intact.
    return {
        'directory-size': [(directory, 16, 12)],
        'directory-allocation': [(directory, 24, 1)],
        'entry-type': [(entry, 29, 2), (hashed, 29, 2)],
        'link-nul': [(link, 5, 0)],
        'link-mode': [(inode, 52, 0o376)],
        'ref-index': [(ref, 0, ref[0] ^ 1)],
        'index-name': [(entry, 30, ord('V'))],
    }


def damage(data: bytes, name: str) -> bytes:
    if name not in CASES:
        raise ValueError('unknown tree fault')
    snapshot = cow_media.inspect(data)
    address = snapshot.slots[cow_media._MOVED.index(5)]
    starts = [address + stripe for stripe in cow_media._STRIPES]
    size = cow_media.LEAF
    block = bytearray(data[starts[0]:starts[0] + size])
    try:
        edits = _targets(block)[name]
    except KeyError as exc:
        raise ValueError('missing population item') from exc
    for body, offset, value in edits:
        body[offset] = value
    block[:4] = pack('<I', cow_media.crc32c(block[32:]))
    result = bytearray(data)
    for start in starts:
        result[start:start + size] = block
    output = bytes(result)
    _require(cow_media.inspect(output) == snapshot)
    return output
