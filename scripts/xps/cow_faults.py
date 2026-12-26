"""Test-only graph cuts for the generation-10 projected DUP fixture."""
from struct import pack, unpack_from

if __package__:
    from .persist_format import crc32c
else:
    from persist_format import crc32c

CASES = ('stripe', 'inode', 'separator', 'extent', 'free', 'geometry')
_SIZE = 128 << 20
_NODE = 16384
# owner: logical, generation, item count, physical mirror displacements
_LAYOUT = {
    3: (22036480, 9, 4, 0, 8 << 20),
    1: (30474240, 10, 12, 8 << 20, 40 << 20),
    2: (30572544, 10, 10, 8 << 20, 40 << 20),
    5: (30588928, 10, 16, 8 << 20, 40 << 20),
    10: (30605312, 10, 10, 8 << 20, 40 << 20),
}


def _require(ok):
    if not ok:
        raise ValueError('not the expected pristine DUP projection')


def _checked(image, pos, size):
    block = image[pos:pos + size]
    _require(block[:32] == pack('<I28x', crc32c(block[32:])))
    return block


def _item(block, slot, obj, kind, key, start, size):
    _require(unpack_from('<QBQII', block, 101 + 25 * slot) ==
             (obj, kind, key, start - 101, size))
    return block[start:start + size]


def _validate(image):
    _require(len(image) == _SIZE and image[:4096] ==
             pack('<8sQQQQ4056x', b'BTRCOW01', _SIZE, 4096, _NODE, 1))
    primary = _checked(image, 65536, 4096)
    mirror = _checked(image, 67108864, 4096)
    _require(primary[32:48] == mirror[32:48] and primary[56:] == mirror[56:])
    _require(primary[48:56] == pack('<Q', 65536) and mirror[48:56] == pack('<Q', 67108864))
    _require(primary[64:96] == pack('<8sQQQ', b'_BHRfS_M', 10, 30474240, 22036480))
    _require(unpack_from('<Q', primary, 112) == (_SIZE,) and
             unpack_from('<II', primary, 144) == (4096, _NODE))
    leaves = {}
    for owner, (logical, gen, count, a, b) in _LAYOUT.items():
        leaf = _checked(image, logical + a, _NODE)
        _require(leaf == image[logical + b:logical + b + _NODE])
        _require(leaf[32:56] == primary[32:48] + pack('<Q', logical))
        _require(leaf[80:101] == pack('<QQIB', gen, owner, count, 0))
        leaves[owner] = leaf
    for slot, owner, start in ((0, 2, 15945), (3, 5, 15050), (9, 10, 13524)):
        root = _item(leaves[1], slot, owner, 132, 0, start, 439)
        _require(root[176:184] == pack('<Q', _LAYOUT[owner][0]))
    for slot, key, start, size, flags, first in (
            (2, 22020096, 16094, 8 << 20, 34, 22020096),
            (3, 30408704, 15982, 32 << 20, 36, 38797312)):
        chunk = _item(leaves[3], slot, 256, 228, key, start, 112)
        _require(chunk[:32] == pack('<QQQQ', size, 2, 65536, flags))
        _require(chunk[44:64] == pack('<HHQQ', 2, 1, 1, first))
        _require(chunk[80:96] == pack('<QQ', 1, first + size))
    fs = leaves[5]
    entry = _item(fs, 3, 256, 84, 1995961810, 16140, 36)
    _require(entry[:9] == pack('<QB', 257, 1) and entry[27:] == b'\x06\0\x01marker')
    inode = _item(fs, 8, 257, 1, 0, 15838, 160)
    _require(inode[16:32] == pack('<QQ', 13, 13))
    data = _item(fs, 10, 257, 108, 0, 15788, 34)
    _require(data[8:] == pack('<Q5x', 13) + b'hello linux!\n')
    ref = _item(leaves[2], 8, 30588928, 169, 0, 16087, 33)
    _require(ref == pack('<QQQBQ', 1, 10, 2, 176, 5))
    info = _item(leaves[10], 5, 30408704, 198, 32 << 20, 16360, 8)
    _require(info == pack('<Q', 4))
    return leaves


def fault(image: bytes, name: str) -> bytes:
    """Return a resealed negative control without following input addresses."""
    if name not in CASES:
        raise ValueError('unknown graph cut')
    leaves = _validate(image)
    owner, offset, value = {
        'stripe': (5, 15788 + 21, b'H'),  # inline data, first mirror only
        'inode': (5, 15838 + 16, pack('<Q', 14)),
        'separator': (5, 101 + 3 * 25 + 9, pack('<Q', 1995961811)),
        'extent': (2, 16087 + 25, pack('<Q', 4)),  # tree block backref owner
        'free': (10, 16360, pack('<I', 5)),
        'geometry': (3, 15982 + 56, pack('<Q', _SIZE)),
    }[name]
    block = bytearray(leaves[owner])
    block[offset:offset + len(value)] = value
    block[:4] = pack('<I', crc32c(block[32:]))
    logical, _, _, a, b = _LAYOUT[owner]
    view = memoryview(image)
    parts = [view[:logical + a], block]
    end = logical + a + _NODE
    if name != 'stripe':
        parts.extend((view[end:logical + b], block))
        end = logical + b + _NODE
    return b''.join((*parts, view[end:]))
