"""Full working-set saves on disposable Btrfs namespaces. No disk path interface."""
from hashlib import sha256
import os
from pathlib import Path
import secrets
from struct import pack, pack_into
import tempfile

if __package__:
    from . import arch_userspace, compare, cow_linux, cow_media as media, cow_sectors as disk
    from . import cow_tree, guest_build, sector_faults, test_persist_media as vm
else:
    import arch_userspace, compare, cow_linux, cow_media as media, cow_sectors as disk
    import cow_tree, guest_build, sector_faults, test_persist_media as vm


LIMIT = 960 * 4096
_FOLDER = b'/persist/project'
_WRITE = b'/usr/bin/cat /source > /persist/project/document\n'
_COMMIT = b'/usr/bin/sync /persist/project/document\nprintf "synced\\n"\nexit 7\n'
_PREPARE = b'printf "staged\\n"\n'


def _hash(data):
    return sha256(data).hexdigest().encode('ascii')


def _linux(work, image, marker, files):
    # The independent Linux guest receives no expected data or hashes.
    archive = cow_linux._control(cow_linux._START + cow_tree._LIST, ('/usr/bin/readlink',))
    rows = []

    def regular(path, body):
        if body in archive or _hash(body) in archive:
            raise ValueError('Linux reader contains workspace data')
        rows.extend((path + b' 81a4 0 0 1 ' + str(len(body)).encode('ascii'),
                     _hash(body) + b'  ' + path))

    regular(b'/mnt/marker', marker)
    rows.append(b'/mnt/project 41ed 0 0 1')
    for name, data in sorted(files.items()):
        regular(b'/mnt/project/' + name, data)
    allocation = sum((len(data) + 4095) & -4096 for data in files.values())
    cow_linux._check_image(work, image, archive, rows, data_bytes=allocation)


def _moved(image):
    """Build one foreign placement in memory, not a repair routine.

    Move the known single extent by 1 MiB. Correct both DUP metadata copies,
    the extent reference, checksum key and both free gaps. Linux must accept
    the result independently before it can serve as a positive control.
    """
    snap = media.inspect(image)
    ((base, length, ino, size),) = disk.sectors(image)
    if (base, length, size) != (disk.BASE, LIMIT, LIMIT):
        raise ValueError('expected a single low, full-sized extent')
    gap = 1 << 20
    moved = base + gap
    out = bytearray(image)
    out[moved:moved+length] = image[base:base+length]
    for index in (1, 2, 3, 5):
        logical = snap.slots[index]
        leaf = media._leaf(image, snap.fsid, disk.OWNERS[index], logical, snap.generation)
        items = disk._items(leaf)
        if index == 1:
            items[moved, 168, length] = items.pop((base, 168, length))
        elif index == 2:
            raw = bytearray(items[ino, 108, 0])
            pack_into('<Q', raw, 21, moved)
            items[ino, 108, 0] = raw
        elif index == 3:
            items[base, 198, disk.END - base] = pack('<II', 2, 0)
            del items[base + length, 199, disk.END - base - length]
            items[base, 199, gap] = b''
            items[moved + length, 199, disk.END - moved - length] = b''
        else:
            owner = (1 << 64) - 10
            items[owner, 128, moved] = items.pop((owner, 128, base))
        rebuilt = bytearray(leaf[:101].ljust(media.LEAF, b'\0'))
        pack_into('<I', rebuilt, 96, len(items))
        end = media.LEAF
        for i, (key, value) in enumerate(sorted(items.items())):
            end -= len(value)
            if end < 101 + 25 * len(items):
                raise ValueError('oversized displaced layout')
            pack_into('<QBQII', rebuilt, 101 + 25*i, *key, end - 101, len(value))
            rebuilt[end:end+len(value)] = value
        pack_into('<I', rebuilt, 0, media.crc32c(rebuilt[32:]))
        for stripe in media._STRIPES:
            start = logical + stripe
            out[start:start+media.LEAF] = rebuilt
    result = bytes(out)
    if disk.sectors(result) != ((moved, length, ino, size),):
        raise ValueError('wrong relocated run')
    return result


def _cut(before, partial, expected):
    """All data and both fresh metadata stripes, but neither superblock."""
    state = media.inspect(before)
    if media.inspect(partial) != state or disk.sectors(partial) != disk.sectors(before):
        raise ValueError('failed publication modified the live graph')
    fresh = [a for a in media._SLOTS if a not in state.slots][:6]
    allowed = [(a + s, media.LEAF) for a in fresh for s in media._STRIPES]
    for i, a in zip(disk.ROWS, fresh):
        media._leaf(partial, state.fsid, disk.OWNERS[i], a, state.generation + 1)
    start = disk.END - LIMIT
    if (before[start:disk.END] == partial[start:disk.END] or
            partial[start:disk.END] != expected.ljust(LIMIT, b'\0')):
        raise ValueError('failed publication did not stage the expected data')
    media._edits(before, partial, [*allowed, (start, LIMIT)])


def exercise(work, loader, flat):
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    initial = cow_linux.initial(work, marker)
    tools = arch_userspace._files(('/bin/sh', '/usr/bin/mkdir', '/usr/bin/cat',
                                  '/usr/bin/rm', '/usr/bin/sync', '/usr/bin/sha256sum'))

    def medium(script, *absent, **extra):
        files = {**tools, '/init': vm._SHELL + script, **extra}
        boot = compare.carrier('persistent', files, work)
        if any(body in boot[1] or _hash(body) in boot[1] for body in (marker, *absent)):
            raise ValueError('reader supplied a workspace answer')
        return boot

    def unchanged(image, archive, code, output=b''):
        result, after = vm._boot(work, loader, flat, archive, image)
        if code is None:
            if result != vm._BAD:
                raise ValueError('corrupt workspace reached init')
        else:
            vm._check(result, code, output)
        if after != image:
            raise ValueError('unsuccessful or read-only operation modified the volume')

    def cold(image, files):
        names = sorted(files)
        paths = [_FOLDER + b'/' + name for name in names]
        script = b'/usr/bin/cat /persist/marker\n/usr/bin/sha256sum ' + b' '.join(paths) + b'\nexit 7\n'
        reader = medium(script, *files.values())
        expected = marker + b''.join(_hash(files[n]) + b'  ' + p + b'\n' for n, p in zip(names, paths))
        unchanged(image, reader, 7, expected)
        return reader

    def save(before, archive, files):
        result, saved = vm._boot(work, loader, flat, archive, before)
        vm._check(result, 7, b'synced\n')
        snap = disk.transition(before, saved)
        contents = [saved[a:a+n] for a, _, _, n in disk.sectors(saved)]
        if contents != list(files.values()):
            raise ValueError('on-disk extents differ from project bytes')
        _linux(work, saved, marker, files)
        print('Btrfs workspace fsync and Linux check:', snap.generation,
              tuple(map(len, contents)), sha256(saved).hexdigest(), flush=True)
        return saved

    # Explicit sync, never a zero-status exit publication. Round-trip every
    # byte of a full regular file, then replace it with a two-extent project.
    source = secrets.token_bytes(LIMIT)
    original = {b'document': source}
    start = medium(b'/usr/bin/mkdir /persist/project\n' + _WRITE + _COMMIT, **{'/source': source})
    first = save(initial, start, original)
    del initial
    cold(first, original)
    # Commit-time rejection for a named file, separate from the O_TMPFILE
    # link-time EFBIG and the per-file sector rounding case below.
    too_big = medium(b'printf x >> /persist/project/document\n' + _PREPARE, source)
    unchanged(first, too_big, 126, b'staged\n')
    document = secrets.token_bytes(1 << 20)
    preview = secrets.token_bytes(LIMIT - len(document) - 3072)
    project = {b'document': document, b'preview': preview}
    inputs = {'/source': document, '/preview': preview}
    write = _WRITE + b'/usr/bin/cat /preview > /persist/project/preview\n'
    attempt = medium(write + _PREPARE, source, **inputs)
    result, partial = vm._boot(work, loader, flat, attempt, first, scenario='cow-secondary')
    vm._check(result, 126, b'staged\n')
    _cut(first, partial, document + preview)
    cold(partial, original)
    print('Recovered full old workspace after failed second superblock write', flush=True)
    second = save(partial, medium(write + _COMMIT, source, **inputs), project)
    del partial
    reader = cold(second, project)
    # Raw bytes still fit. Rounding the third, non-inline file costs sector 961.
    extra = medium(b'/usr/bin/cat /extra > /persist/project/extra\n' + _PREPARE,
                   *project.values(), **{'/extra': secrets.token_bytes(2049)})
    unchanged(second, extra, 126, b'staged\n')
    for kind in ('user-byte', 'eof-padding'):
        broken = sector_faults.damage(second, kind)
        unchanged(broken, reader, None)
        del broken
    print('Rejected named-file and aggregate overflow, final-sector data and padding faults', flush=True)
    # Force the other direction too. The six-row publication must reclaim
    # the original low window without touching the currently active high run.
    revision = secrets.token_bytes(LIMIT)
    replace = medium(b'/usr/bin/rm /persist/project/preview\n' + _WRITE + _COMMIT,
                     source, *project.values(), **{'/source': revision})
    revised = {b'document': revision}
    third = save(second, replace, revised)
    cold(third, revised)
    del second, third

    # A centered live run straddles both windows. A full replacement must
    # fail before any I/O. The exact remaining suffix must still be usable.
    moved = _moved(first)
    del first
    _linux(work, moved, marker, original)
    cold(moved, original)
    unchanged(moved, medium(_WRITE + _PREPARE, source, **{'/source': secrets.token_bytes(LIMIT)}),
              126, b'staged\n')
    suffix = secrets.token_bytes(disk.END - disk.BASE - (1 << 20) - LIMIT)
    final = {b'document': suffix}
    saved = save(moved, medium(_WRITE + _COMMIT, source, **{'/source': suffix}), final)
    cold(saved, final)
    print('Displaced workspace: rejected overlap, replaced into exact free suffix', flush=True)


if __name__ == '__main__':
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        exercise(work, *compare._images(work, guest_build.kernel_build(work)))
