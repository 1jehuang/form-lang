"""Single-fault byte challenges for a healthy Form regular-data run."""
from struct import pack_into, unpack_from

if __package__:
    from . import cow_media as media, cow_sectors as cow
else:
    import cow_media as media
    import cow_sectors as cow

FAULTS = ('user-byte', 'eof-padding', 'checksum-key', 'regular-offset',
          'data-ref', 'group-used', 'free-gap')


def damage(data: bytes, name: str) -> bytes:
    if name not in FAULTS:
        raise ValueError(f'unknown fault: {name}')
    run = cow.sectors(data)
    target = next((r for r in run if r[3] < r[1]), None)
    if target is None:
        raise ValueError('need a padded regular extent')
    base, length, ino, size = target
    first = run[0][0]
    used = sum(r[1] for r in run)
    page = media.PAGE
    out = bytearray(data)
    if name == 'user-byte':
        out[base + size - 1] ^= 1
        return bytes(out)

    slots = media.inspect(data).slots

    def item(row, key):
        nonlocal leaf, address
        address = slots[row]
        start = address + media._STRIPES[0]
        leaf = out[start:start + media.LEAF]
        count, = unpack_from('<I', leaf, 96)
        pos, = (p for p in range(101, 101 + count * 25, 25)
                if unpack_from('<QBQ', leaf, p) == key)
        return pos + 9, 101 + unpack_from('<I', leaf, pos + 17)[0]

    leaf = address = None
    if name in ('eof-padding', 'checksum-key'):
        offset, payload = item(5, ((1 << 64) - 10, 128, first))
        if name == 'checksum-key':
            pack_into('<Q', leaf, offset, first + page)
        else:
            out[base + size] = 1
            sector = base + length - page
            crc = media.crc32c(out[sector:sector + page])
            pack_into('<I', leaf, payload + 4 * ((sector - first) // page), crc)
    elif name == 'regular-offset':
        _, payload = item(2, (ino, 108, 0))
        pack_into('<Q', leaf, payload + 37, page)
    elif name == 'data-ref':
        _, payload = item(1, (base, 168, length))
        pack_into('<Q', leaf, payload + 41, page)  # inline data-ref file offset
    elif name == 'group-used':
        _, payload = item(7, (cow.BASE, 192, cow.END - cow.BASE))
        pack_into('<Q', leaf, payload, used + page)
    else:
        # Shorten the larger of the two possible boundary gaps.
        start, span = max(((cow.BASE, first - cow.BASE),
                           (first + used, cow.END - first - used)), key=lambda g: g[1])
        offset, _ = item(3, (start, 199, span))
        pack_into('<Q', leaf, offset, span - page)

    pack_into('<I', leaf, 0, media.crc32c(leaf[32:]))
    for stripe in media._STRIPES:
        start = address + stripe
        out[start:start + media.LEAF] = leaf
    return bytes(out)
