"""Test only: non-default writable @, independently read in a disposable Linux VM."""
import re
from struct import pack, unpack_from


def _items(block, count):
    if unpack_from('<I', block, 96)[0] != count:
        raise ValueError('wrong leaf item count')
    rows = {}
    end = len(block) - 101
    last = None
    for i in range(count):
        owner, kind, key, pos, size = unpack_from('<QBQII', block, 101 + 25*i)
        index = owner, kind, key
        if (last is not None and index <= last) or pos < count * 25 or pos + size != end:
            raise ValueError('unordered or unpacked leaf')
        rows[index] = block[101 + pos:101 + end]
        end, last = pos, index
    return rows


def _directory(record, owner, offset, name):
    if (not record or len(record) != 30 + len(name)
            or record[:17] != pack('<QBQ', owner, 132, offset)
            or record[25:] != pack('<HHB', 0, len(name), 2) + name):
        raise ValueError('wrong root directory entry')


def _profile(roots, top):
    # The same name hashes and root reference layout as btrfs_fixture._siblings.
    _directory(roots.get((6, 84, 2378154706)), 5, (1 << 64) - 1, b'default')
    ref = pack('<QQHc', 256, 2, 1, b'@')
    if (roots.get((5, 156, 256)) != ref or roots.get((256, 144, 5)) != ref
            or sum(kind in (144, 156) for _, kind, _ in roots) != 2):
        raise ValueError('wrong @ references')
    if set(top) != {(256, 1, 0), (256, 12, 256), (256, 84, 512897553), (256, 96, 2)}:
        raise ValueError('unexpected top-level inventory')
    entry = top[256, 84, 512897553]
    _directory(entry, 256, 0, b'@')
    if entry != top[256, 96, 2]:
        raise ValueError('wrong @ index')


def inspect(data):
    """Slots: root, extents, @, free space, top level, then cow_media._KEEP."""
    if __package__:
        from . import cow_media as media
    else:
        import cow_media as media
    state = media._inspect(data, split=False, at=True)
    if unpack_from('<Q', data, media.PRIMARY + 120)[0] != 180224:
        raise ValueError('wrong subvolume allocation')

    def rows(slot, count):
        # _inspect has already bound both mirrors to the owner and epoch.
        start = state.slots[slot] + media._STRIPES[0]
        return _items(data[start:start + media.LEAF], count)

    _profile(rows(0, 15), rows(4, 4))
    return state


def initial(work, token):
    if __package__:
        from . import cow_linux
    else:
        import cow_linux
    data = cow_linux._initial(work, token, at=True)
    inspect(data)
    if token not in data:
        raise ValueError('missing inline marker')
    return data


# Fixed guest code only. No host mount and no expected bytes in the initrd.
_PROBE = br'''test "$(cat /sys/class/block/vda/size)" = 262144
btrfs check --readonly /dev/vda
printf 'BTRFS CHECK OK\n'
mount -n -t btrfs -o ro,nosuid,nodev,noexec,nodiscard,subvolid=5 /dev/vda /mnt
id=$(btrfs inspect-internal rootid /mnt)
printf 'BTRFS TOP %s\n' "$id"
for f in /mnt/* /mnt/.[!.]* /mnt/..?*; do
    test ! -L "$f"
    if test -e "$f"; then
        test "$f" = /mnt/@
        test -d "$f"
        id=$(btrfs inspect-internal rootid "$f")
        printf 'BTRFS CHILD %s %s\n' "$id" "$f"
    fi
done
umount -n /mnt
printf 'BTRFS TOP END\n'
mount -n -t btrfs -o ro,nosuid,nodev,noexec,nodiscard,subvol=@ /dev/vda /mnt
id=$(btrfs inspect-internal rootid /mnt)
printf 'BTRFS SELECTED %s\n' "$id"
'''


def _receipt(out, expected, release):
    out = out.replace(b'\r\n', b'\n')
    if b'\r' in out:
        raise ValueError('bad Linux serial line')
    lines = out.removesuffix(b'\n').split(b'\n')
    done = b'FORM CONTROL DONE'
    evidence = [line for line in lines if any(s in line for s in (
        b'Linux version', b'error found', b'BTRFS ', b'/mnt/', b'FORM SQL', done))]
    banner = rb'(?:\[ *[0-9]+\.[0-9]+\] )?Linux version ' + re.escape(release) + rb' .+'
    if not evidence or not re.fullmatch(banner, evidence[0]):
        raise ValueError('wrong Linux witness')
    wanted = [b'found 180224 bytes used, no error found', b'BTRFS CHECK OK',
              b'BTRFS TOP 5', b'BTRFS CHILD 256 /mnt/@', b'BTRFS TOP END',
              b'BTRFS SELECTED 256', b'BTRFS FILES', *expected, b'BTRFS END', done]
    if evidence[1:] != wanted or lines[-1] != done:
        raise ValueError('wrong check, mount, inventory or unmount evidence')
    # Kernel messages may accompany mounts, but never split an inventory.
    for start, stop in ((2, 4), (5, len(wanted) - 2)):
        if lines[lines.index(wanted[start]):lines.index(wanted[stop])+1] != wanted[start:stop+1]:
            raise ValueError('unexpected inventory row')


def _validate(files):
    if (type(files) is not dict or set(files) not in ({'marker'}, {'marker', 'tmpfile'})
            or any(type(v) is not bytes or not re.fullmatch(rb'[a-f0-9]{32}\n', v)
                   for v in files.values())):
        raise ValueError('expected marker and optional tmpfile')


def verify(work, data, files):
    """Only the host oracle receives the expected marker and optional response."""
    _validate(files)
    if __package__:
        from . import cow_linux
    else:
        import cow_linux
    expected = cow_linux._expected(files)
    probe = cow_linux._START + _PROBE + cow_linux._FILES + cow_linux._UNMOUNT
    archive = cow_linux._control(probe, ('/usr/bin/cat',))
    if any(value in archive for value in files.values()):
        raise ValueError('Linux archive contains expected content')
    cow_linux._check_image(work, data, archive, expected, subvolume=True)
