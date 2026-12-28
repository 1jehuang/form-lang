"""Independent byte checks for the tiny, two-superblock Btrfs test volume.

This is not a filesystem implementation or a general Btrfs parser. Inputs are
bytes from freshly made test images; there is no path or write interface.
"""
from dataclasses import dataclass
from struct import pack, unpack_from

if __package__:
    from .persist_format import crc32c
else:
    from persist_format import crc32c


SIZE = 128 << 20
PAGE = 4096
LEAF = 16384
PRIMARY = 64 << 10
SECONDARY = 64 << 20
ANCHOR = pack('<8s4Q', b'BTRCOW01', SIZE, PAGE, LEAF, 1).ljust(PAGE, b'\0')
_SLOTS = range(29 << 20, 30 << 20, LEAF)
_STRIPES = (8 << 20, 40 << 20)
_MOVED = (1, 2, 5, 10)  # root tree, extent tree, filesystem and free space
_KEEP = (4, 7, 9, 11, (1 << 64) - 9)


@dataclass(frozen=True)
class Snapshot:
    fsid: bytes
    generation: int
    slots: tuple[int, ...]


def _valid_crc(block):
    return len(block) >= 32 and pack('<I28x', crc32c(block[32:])) == block[:32]


def _super(image, offset):
    block = image[offset:offset+PAGE]
    if (not _valid_crc(block) or unpack_from('<Q', block, 48)[0] != offset
            or block[64:72] != b'_BHRfS_M' or unpack_from('<Q', block, 112)[0] != SIZE
            or unpack_from('<Q', block, 96)[0] != 0  # no pending log tree
            or unpack_from('<II', block, 144) != (PAGE, LEAF)):
        raise ValueError('unexpected Btrfs superblock')
    return block


def _leaf(image, fsid, owner, address, generation):
    if address not in _SLOTS:
        raise ValueError('metadata outside the test window')
    block, mirror = (image[address+s:address+s+LEAF] for s in _STRIPES)
    if (block != mirror or not _valid_crc(block) or block[32:48] != fsid
            or unpack_from('<Q', block, 48)[0] != address
            or unpack_from('<QQ', block, 80) != (generation, owner) or block[100] != 0):
        raise ValueError('unbound Btrfs leaf')
    return block


def inspect(image: bytes, *, split=False) -> Snapshot:
    """Use the alternate super only for observing a deliberately torn write."""
    return _inspect(image, split=split, at=False)


def _inspect(image, *, split, at):
    owners = ((1, 2, 256, 10, 5) if at else _MOVED) + _KEEP
    count = 15 if at else 12
    if type(image) is not bytes or len(image) != SIZE or image[:PAGE] != ANCHOR:
        raise ValueError('expected a designated Btrfs test namespace')
    primary = _super(image, PRIMARY)
    alternate = _super(image, SECONDARY)
    if primary[32:48] != alternate[32:48] or (primary[56:] != alternate[56:]) != split:
        raise ValueError('unexpected Btrfs superblock agreement')
    fsid = primary[32:48]
    generation, address = unpack_from('<QQ', alternate, 72)
    root = _leaf(image, fsid, 1, address, generation)
    slots = {1: address}
    if unpack_from('<I', root, 96)[0] != count:
        raise ValueError('unexpected Btrfs root item count')
    for i in range(count):
        owner, kind, key, pos, length = unpack_from('<QBQII', root, 101 + 25*i)
        if kind != 132:
            continue
        if (owner in slots or owner not in owners or key != 0 or length != 439
                or pos < count * 25 or pos + length > LEAF - 101):
            raise ValueError('invalid Btrfs root item')
        epoch, leaf = unpack_from('<Q8xQ', root, 101 + pos + 160)
        # mkfs can reuse an older leaf (e.g. FS at epoch 6 under root 9).
        # Only transition() requires all four newly written nodes at epoch + 1.
        if not 0 < epoch <= generation:
            raise ValueError('unexpected Btrfs generation')
        _leaf(image, fsid, owner, leaf, epoch)
        slots[owner] = leaf
    if set(slots) != set(owners) or len(set(slots.values())) != len(slots):
        raise ValueError('unexpected Btrfs root set')
    return Snapshot(fsid, generation, tuple(slots[k] for k in owners))


def _edits(before, after, allowed):
    # Compare entire ranges, not a sample or just the advertised used bytes.
    pos = 0
    a, b = memoryview(before), memoryview(after)
    for base, size in sorted(allowed):
        if pos > base or not 0 <= base < base + size <= SIZE or a[pos:base] != b[pos:base]:
            raise ValueError('write outside the fresh Btrfs nodes')
        pos = base + size
    if a[pos:] != b[pos:]:
        raise ValueError('write beyond the last fresh Btrfs node')


def transition(before: bytes, after: bytes, *, cut=None) -> Snapshot:
    """Only the first four unused slots and ordered superblocks may change."""
    start = inspect(before)
    fresh = tuple(address for address in _SLOTS if address not in start.slots)[:4]
    ends = [(address + delta, LEAF) for address in fresh for delta in _STRIPES]
    if cut not in (None, 'cow-primary', 'cow-secondary', 'cow-flush'):
        raise ValueError('invalid Btrfs write cut')
    if cut is None:
        ends.append((PRIMARY, PAGE))
    if cut is None or cut == 'cow-primary':
        ends.append((SECONDARY, PAGE))
    if type(after) is not bytes or len(after) != SIZE or after == before:
        raise ValueError('expected a real Btrfs update')
    _edits(before, after, ends)
    finish = inspect(after, split=cut == 'cow-primary')
    if cut in ('cow-secondary', 'cow-flush'):
        if finish != start:
            raise ValueError('old Btrfs graph changed')
    elif finish != Snapshot(start.fsid, start.generation + 1, fresh + start.slots[4:]):
        raise ValueError('wrong Btrfs copy-on-write publication')
    if cut != 'cow-flush':
        for owner, addr in zip(_MOVED, fresh):
            _leaf(after, start.fsid, owner, addr, start.generation + 1)
    return finish
