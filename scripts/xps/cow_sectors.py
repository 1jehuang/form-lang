"""In-memory data-run oracle for the designated Form fixture, not Linux COW."""
from struct import pack, pack_into, unpack_from

if __package__:
    from . import cow_media as media
else:
    import cow_media as media

PAGE, LEAF = media.PAGE, media.LEAF
BASE, END, LIMIT = 0xd00000, 0x1500000, 960 * PAGE
ROWS = (0, 1, 2, 3, 5, 7)
OWNERS = media._MOVED + media._KEEP


def _q(data, pos):
    return unpack_from('<Q', data, pos)[0]


def _items(block):
    count = unpack_from('<I', block, 96)[0]
    floor = 101 + count * 25
    if floor > LEAF:
        raise ValueError('oversized leaf directory')
    result = {}
    last, end = (), LEAF
    for pos in range(101, floor, 25):
        obj, kind, off, start, size = unpack_from('<QBQII', block, pos)
        key = obj, kind, off
        start += 101
        if key <= last or start < floor or start + size != end:
            raise ValueError('unordered keys or invalid packed item span')
        result[key] = block[start:end]
        last, end = key, start
    return result


def _files(items, epoch):
    data = {k: v for k, v in items.items() if k[1] == 108}
    run = []
    count = 0
    for (ino, kind, off), inode in items.items():
        if kind != 1:
            continue
        count += 1
        if off or len(inode) != 160 or not 256 <= ino < 1 << 31:
            raise ValueError('invalid inode key or length')
        size, allocated = unpack_from('<QQ', inode, 16)
        mode = unpack_from('<I', inode, 52)[0]
        if ino == 256 and not 0x4000 <= mode <= 0x41ff:
            raise ValueError('root inode is not a directory')
        if 0x4000 <= mode <= 0x41ff:
            size = 0  # Directory i_size counts names, not payload.
        elif mode == 0xa1ff:
            if not 0 < size <= 2048:
                raise ValueError('invalid symlink length')
        elif not 0x8000 <= mode <= 0x81ff or size > LIMIT:
            raise ValueError('invalid regular file mode or length')
        rounded = (size + PAGE - 1) & -PAGE
        if allocated != (size if size <= 2048 else rounded):
            raise ValueError('wrong inode allocated bytes')
        if not size:
            continue
        item = data.pop((ino, 108, 0), b'')
        if len(item) < 21 or _q(item, 0) > epoch or any(item[16:20]):
            raise ValueError('missing, future or encoded file extent')
        if size <= 2048:
            if len(item) != size + 21 or item[20] or _q(item, 8) != size:
                raise ValueError('invalid inline extent')
            if mode == 0xa1ff and 0 in item[21:]:
                raise ValueError('embedded NUL in symlink')
            continue
        if len(item) != 53 or item[20] != 1 or _q(item, 8) != rounded or _q(item, 0) != epoch:
            raise ValueError('invalid regular extent header')
        base, length, offset, span = unpack_from('<4Q', item, 21)
        if offset or length != rounded or span != rounded:
            raise ValueError('partial or incorrectly rounded regular extent')
        if base % PAGE or base < BASE or base + length > END:
            raise ValueError('unaligned or out-of-group extent')
        if run and base != run[-1][0] + run[-1][1]:
            raise ValueError('noncontiguous inode-ordered run')
        run.append((base, length, ino, size))
    if data:
        raise ValueError('unowned or extra file extent')
    if (256, 1, 0) not in items or count > 33 or sum(k[1] == 96 for k in items) > 32:
        raise ValueError('missing root inode or excess names')
    if sum(row[1] for row in run) > LIMIT:
        raise ValueError("rounded run exceeds allocation limit")
    return tuple(run)


def _checksums(image, run, items):
    if not run:
        if items:
            raise ValueError('checksum without data')
        return
    key = ((1 << 64) - 10, 128, run[0][0])
    if set(items) != {key} or len(items[key]) != sum(r[1] for r in run) // PAGE * 4:
        raise ValueError('wrong checksum key or coverage')
    cursor = 0
    for base, length, ino, size in run:
        if any(image[base+size:base+length]):
            raise ValueError(f'nonzero EOF padding for inode {ino}')
        for pos in range(base, base + length, PAGE):
            if items[key][cursor:cursor+4] != pack('<I', media.crc32c(image[pos:pos+PAGE])):
                raise ValueError(f'data CRC mismatch at {pos:#x}')
            cursor += 4


def _chunk(image, sb):
    base, epoch = _q(sb, 88), _q(sb, 164)
    if not END <= base < 29 << 20 or base % LEAF or not 0 < epoch <= _q(sb, 72):
        raise ValueError('invalid chunk pointer or generation')
    block = image[base:base+LEAF]
    if (block != image[base+(8<<20):base+(8<<20)+LEAF] or not media._valid_crc(block)
            or block[32:48] != sb[32:48] or _q(block, 48) != base
            or unpack_from('<QQ', block, 80) != (epoch, 3) or block[100]):
        raise ValueError('unbound chunk leaf')
    items = _items(block)
    stripe = pack('<4Q3I2H2Q16s', END-BASE, 2, 65536, 1, 65536, 65536, PAGE,
                  1, 1, 1, BASE, sb[267:283])
    if (tuple(items) != ((1, 216, 1), (256, 228, BASE), (256, 228, END), (256, 228, 29 << 20))
            or items[256, 228, BASE] != stripe or items[1, 216, 1] != sb[201:299]):
        raise ValueError('wrong SINGLE data mapping or device')
    return base, epoch


def _parse(image):
    snap = media.inspect(image)  # Both supers and both copies of every row checked once.
    sb = image[media.PRIMARY:media.PRIMARY+PAGE]
    if not any(snap.fsid) or sb[283:299] != snap.fsid or any(sb[196:201]):
        raise ValueError('invalid device FSID, checksum type or tree level')
    chunk = _chunk(image, sb)
    blocks = [image[a+media._STRIPES[0]:a+media._STRIPES[0]+LEAF] for a in snap.slots]
    epochs = tuple(_q(b, 80) for b in blocks)
    run = _files(_items(blocks[2]), epochs[2])
    used = sum(row[1] for row in run)
    if _q(sb, 120) != 10 * LEAF + used:
        raise ValueError('wrong superblock bytes used')
    groups = {(BASE, 192, END-BASE): pack('<3Q', used, 256, 1),
              (END, 192, 8 << 20): pack('<3Q', LEAF, 256, 34),
              (29 << 20, 192, 32 << 20): pack('<3Q', 9 * LEAF, 256, 36)}
    if _items(blocks[7]) != groups:
        raise ValueError('wrong block group accounting')
    free = {}
    for base, _, length in groups:
        live = ([(run[0][0], used)] if run else []) if base == BASE else []
        if base != BASE:
            live = [(a, LEAF) for a in sorted((*snap.slots, chunk[0])) if base <= a < base+length]
        cursor, count = base, 0
        for addr, span in live + [(base+length, 0)]:
            if cursor < addr:
                free[cursor, 199, addr-cursor] = b''
                count += 1
            cursor = addr + span
        free[base, 198, length] = pack('<II', count, 0)
    if _items(blocks[3]) != free:
        raise ValueError('free space does not complement live extents')
    ledger = _items(blocks[1])
    for owner, addr, epoch in zip((*OWNERS, 3), (*snap.slots, chunk[0]), (*epochs, chunk[1])):
        if ledger.pop((addr, 169, 0), None) != pack('<3QBQ', 1, epoch, 2, 176, owner):
            raise ValueError('wrong metadata extent reference')
    for addr, length, ino, _ in run:
        ref = pack('<3QB3QI', 1, epochs[2], 1, 178, 5, ino, 0, 1)
        if ledger.pop((addr, 168, length), None) != ref:
            raise ValueError(f'wrong data extent reference for inode {ino}')
    if ledger:
        raise ValueError('extra extent reference')
    _checksums(image, run, _items(blocks[5]))
    return snap, run, epochs, sb


def sectors(image: bytes) -> tuple[tuple[int, int, int, int], ...]:
    """Return (physical start, allocated bytes, inode, file size) in inode order."""
    return _parse(image)[1]


def _publication(old, new, snap, epochs):
    slots = range(2859, 3531, 168)
    matches = [p for p in slots if _q(old, p+8) == snap.generation - 1]
    if len(matches) != 1:
        raise ValueError('missing or ambiguous previous backup root')
    pos = 2859 + (matches[0] - 2859 + 168) % 672
    expected = bytearray(old)
    pack_into('<QQ', expected, 72, snap.generation, snap.slots[0])
    pack_into('<Q', expected, 120, _q(new, 120))
    if _q(old, 563) == snap.generation - 1:
        pack_into('<Q', expected, 563, snap.generation)
    for j, i in enumerate((0, None, 1, 2, 4, 5)):
        pair = (_q(old, 88), _q(old, 164)) if i is None else (snap.slots[i], epochs[i])
        pack_into('<QQ', expected, pos + j*16, *pair)
    pack_into('<3Q48x', expected, pos+96, media.SIZE, _q(new, 120), 1)
    if expected[32:] != new[32:]:
        raise ValueError('unexpected superblock publication or backup record')


def _placement(old, new):
    # The new extent must not intersect even one byte of the active run,
    # regardless of which canonical window (if either) the old run used.
    start, size = new[0][0], sum(row[1] for row in new)
    if any(start < base + length and base < start + size for base, length, _, _ in old):
        raise ValueError('replacement overlaps live data')
    target = BASE
    if old and old[0][0] < BASE + LIMIT:
        target = max(END - LIMIT, old[-1][0] + old[-1][1])
    if start != target or start + size > END:
        raise ValueError('wrong fresh data run base')
    return start, size


def transition(before: bytes, after: bytes) -> media.Snapshot:
    """Check a successful six-row Form publication, including deletion of the last run."""
    start, old, _, prior = _parse(before)
    finish, new, epochs, current = _parse(after)
    if not old and not new:
        raise ValueError('expected at least one nonempty run')
    fresh = [a for a in media._SLOTS if a not in start.slots][:6]
    slots = list(start.slots)
    for i, address in zip(ROWS, fresh):
        slots[i] = address
        if epochs[i] != start.generation + 1:
            raise ValueError(f'stale publication row {i}')
    if finish != media.Snapshot(start.fsid, start.generation + 1, tuple(slots)):
        raise ValueError('unexpected six-row publication')
    _publication(prior, current, finish, epochs)
    allowed = [(a+s, LEAF) for a in fresh for s in media._STRIPES]
    allowed.extend(((media.PRIMARY, PAGE), (media.SECONDARY, PAGE)))
    if new:
        allowed.append(_placement(old, new))
    media._edits(before, after, allowed)
    return finish
