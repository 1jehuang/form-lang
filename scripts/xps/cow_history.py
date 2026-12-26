"""Recover two fixed fixture payloads, without interpreting database contents."""
from struct import pack, unpack_from

if __package__:
    from . import cow_media as media, cow_sectors as cow
else:
    import cow_media as media, cow_sectors as cow

DB, JOURNAL, SPACE = 24576, 16928, 20480


def _marker(items):
    if any((ino, 108, 0) not in items for ino, kind, _ in items if kind == 1 and ino != 256):
        raise ValueError("unexpected additional inode")
    inline = [(ino, value[21:]) for (ino, kind, _), value in items.items()
              if kind == 108 and value[20] == 0]
    if len(inline) != 1 or len(inline[0][1]) != 33:
        raise ValueError('expected one inline marker')
    ino, payload = inline[0]
    if unpack_from('<I', items[ino, 1, 0], 52)[0] >> 12 != 8:
        raise ValueError('marker is not regular')
    return ino, payload


def checkpoint(image: bytes) -> tuple[bytes, bytes]:
    """Require the active DB and its immediate predecessor with journal."""
    current = cow.sectors(image)
    snap = media.inspect(image)
    sb = image[media.PRIMARY:media.PRIMARY + media.PAGE]
    epoch = snap.generation - 1
    slots = range(2859, 3531, 168)
    prior = [p for p in slots if cow._q(sb, p + 8) == epoch]
    if epoch < 1 or len(prior) != 1:
        raise ValueError('missing or ambiguous predecessor')
    pos = prior[0]
    active = 2859 + (pos - 2859 + 168) % 672
    if [p for p in slots if cow._q(sb, p + 8) == snap.generation] != [active]:
        raise ValueError('unexpected active backup slot')
    if len(current) != 1 or current[0][1::2] != (DB, DB):
        raise ValueError('expected current database only')
    current_fs = media._leaf(image, snap.fsid, 5, snap.slots[2], snap.generation)
    marker = _marker(cow._items(current_fs))
    # Both publications are six-row updates. Chunk and device roots persist.
    for p, generation, used in ((active, snap.generation, DB), (pos, epoch, DB + SPACE)):
        if sb[p+96:p+168] != pack('<3Q48x', media.SIZE, 10 * media.LEAF + used, 1):
            raise ValueError('backup accounting mismatch')
        if unpack_from('<QQ', sb, p+16) != (cow._q(sb, 88), cow._q(sb, 164)):
            raise ValueError('backup chunk mismatch')
        root = cow._q(sb, p)
        items = cow._items(media._leaf(image, snap.fsid, 1, root, generation))
        addresses = [root]
        for i, owner in enumerate(cow.OWNERS[1:], 1):
            item = items.get((owner, 132, 0), b'')
            if len(item) != 439:
                raise ValueError('missing root item')
            gen, addr = unpack_from('<Q8xQ', item, 160)
            if not 0 < gen <= generation or (i in cow.ROWS and gen != generation):
                raise ValueError('stale root item')
            if i not in cow.ROWS and addr != snap.slots[i]:
                raise ValueError('changed retained root')
            addresses.append(addr)
            block = media._leaf(image, snap.fsid, owner, addr, gen)
            if i == 2:
                fs = cow._items(block)
            if i == 5:
                sums = cow._items(block)
        for j, i in enumerate((0, None, 1, 2, 4, 5)):
            if i is not None:
                addr = addresses[i]
                gen = generation if i != 4 else cow._q(items[4, 132, 0], 160)
                if unpack_from('<QQ', sb, p+j*16) != (addr, gen):
                    raise ValueError('backup root mismatch')
        if p == active and tuple(addresses) != snap.slots:
            raise ValueError('wrong active roots')
    fresh = [a for a in media._SLOTS if a not in addresses][:6]
    if [snap.slots[i] for i in cow.ROWS] != fresh:
        raise ValueError('unexpected metadata placement')
    old = cow._files(fs, epoch)
    base, _, ino, _ = current[0]
    if (len(old) != 2 or old[0][1:] != (DB, ino, DB) or old[1][1::2] != (SPACE, JOURNAL)
            or _marker(fs) != marker):
        raise ValueError('wrong predecessor files')
    start = old[0][0]
    if {start, base} != {cow.BASE, cow.END - cow.LIMIT}:
        raise ValueError('unexpected data placement')
    cow._checksums(image, old, sums)
    saved = image[start:start+DB]
    if saved != image[base:base+DB]:
        raise ValueError('database changed')
    return saved, image[start+DB:start+DB+JOURNAL]
