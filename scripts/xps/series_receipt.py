"""Offline endpoint checks for two or more commits, not a write trace."""
if __package__:
    from . import persist_format as fmt
else:
    import persist_format as fmt


def _pair(image: bytes, limit: int) -> tuple[int, bytes, bytes]:
    # read validates both headers and the selected bank only.
    epoch, newest = fmt.read(image)
    slot = (epoch - 1) % 2
    _, length, checksum = fmt._header(image, slot)
    if max(length, len(newest)) > limit:
        raise ValueError('body exceeds aligned bank span')
    start = fmt.BANK * (1 + slot)
    previous = image[start:start + length]
    padding = image[start + length:start + fmt._rounded(length)]
    if fmt.crc32c(previous) != checksum or any(padding):
        raise ValueError('invalid previous checksum or padding')
    if not previous.startswith(fmt.MAGIC) or not previous.endswith(fmt.FOOTER):
        raise ValueError('invalid previous FORMV1 envelope')
    return epoch, previous, newest


def recent(before: bytes, after: bytes, limit: int) -> tuple[int, bytes, bytes]:
    """Return final epoch and last two bodies in chronological order.

    Overwritten generations and unused pages inside the span are unconstrained.
    """
    if type(limit) is not int or not fmt.PAGE <= limit <= fmt.BANK or limit % fmt.PAGE:
        raise ValueError('invalid bank span')
    if type(before) is not bytes or type(after) is not bytes:
        raise ValueError('expected immutable images')
    baseline = _pair(before, limit)[0]
    result = _pair(after, limit)
    if result[0] < baseline + 2:
        raise ValueError('expected at least two successors')
    # Both anchors already equal the fixed anchor.
    for lo, hi in ((3 * fmt.PAGE, fmt.BANK),
                   (fmt.BANK + limit, 2 * fmt.BANK),
                   (2 * fmt.BANK + limit, fmt.SIZE)):
        if before[lo:hi] != after[lo:hi]:
            raise ValueError('change outside series extent')
    return result
