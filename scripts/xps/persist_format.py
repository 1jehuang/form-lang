"""Offline two-slot volume oracle. FORMV1 records are opaque."""
from struct import pack, unpack_from

PAGE = 4096
BANK = 4194304
SIZE = 16777216
ANCHOR = pack('<8s4Q', b'PVROOT01', SIZE, PAGE, BANK, 1).ljust(PAGE, b'\0')
MAGIC = b'FORMV1\0\0'
FOOTER = bytes(56)


def _entry(x):
    for _ in range(8):
        x = (x >> 1) ^ (0x82F63B78 if x & 1 else 0)
    return x


_TABLE = tuple(map(_entry, range(256)))


def crc32c(data: bytes) -> int:
    value = 0xFFFFFFFF
    for byte in data:
        value = (value >> 8) ^ _TABLE[(value ^ byte) & 255]
    return value ^ 0xFFFFFFFF


def initial() -> bytes:
    image = bytearray(SIZE)
    image[:PAGE] = ANCHOR
    body = MAGIC + FOOTER
    for slot in (0, 1):
        prefix = pack('<8s3Q', b'PVHEAD01', slot, len(body), crc32c(body))
        h = PAGE * (1 + slot)
        image[h:h+40] = prefix + pack('<Q', crc32c(prefix))
        start = BANK * (1 + slot)
        image[start:start+len(body)] = body
    return bytes(image)


def _header(image, slot):
    offset = PAGE * (1 + slot)
    page = image[offset:offset+PAGE]
    tag, epoch, length, checksum, seal = unpack_from('<8s4Q', page)
    if tag != b'PVHEAD01' or any(page[40:]) or crc32c(page[:32]) != seal:
        raise ValueError('invalid header')
    if epoch >= 1 << 63 or epoch % 2 != slot:
        raise ValueError('invalid epoch')
    if not 64 <= length <= BANK or checksum >= 1 << 32:
        raise ValueError('invalid payload descriptor')
    return epoch, length, checksum


def _rounded(length):
    return (length + PAGE - 1) // PAGE * PAGE


def read(image: bytes) -> tuple[int, bytes]:
    if len(image) != SIZE or image[:PAGE] != ANCHOR:
        raise ValueError('invalid volume geometry or anchor')
    a, b = _header(image, 0), _header(image, 1)
    if abs(a[0] - b[0]) != 1:
        raise ValueError('nonconsecutive epochs')
    epoch, length, checksum = max(a, b)
    start = BANK * (1 + epoch % 2)
    body = bytes(image[start:start+length])
    if crc32c(body) != checksum or any(image[start+length:start+_rounded(length)]):
        raise ValueError('invalid selected checksum or padding')
    if not body.startswith(MAGIC) or not body.endswith(FOOTER):
        raise ValueError('invalid FORMV1 envelope')
    return epoch, body


def transition(before: bytes, after: bytes) -> tuple[int, bytes]:
    previous, _ = read(before)
    epoch, body = read(after)
    if epoch != previous + 1:
        raise ValueError('expected one successor')
    index = 1 + epoch % 2
    header, start = PAGE * index, BANK * index
    for lo, hi in ((0, header), (header + PAGE, start),
                   (start + _rounded(len(body)), SIZE)):
        if before[lo:hi] != after[lo:hi]:
            raise ValueError('change outside commit extent')
    return epoch, body
