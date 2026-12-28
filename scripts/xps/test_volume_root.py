"""Cold writable-root evidence on a generated second namespace, never a host disk.

Unittest runs only option and receipt controls. The explicit module entry point
builds a verified image and exercises it on the networkless TCG fixture.
"""
import os
from pathlib import Path
import secrets
from struct import pack, unpack_from
import tempfile
import unittest
from uuid import UUID

if __package__:
    from . import boot_volume, compare, cow_linux, cow_media, cow_subvolume, guest_build, linux_control, persist_format
    from . import test_persist_media as vm
else:
    import boot_volume, compare, cow_linux, cow_media, cow_subvolume, guest_build, linux_control, persist_format
    import test_persist_media as vm


# kExit(0) commits the entire volume. As in test_cow_media, require an
# exact nonzero guest receipt to isolate fsync and leave cold reads inert.
_NO_AUTOSAVE = 7
_BAD_OPTIONS = ('hex', 'dash', 'zero', 'mode', 'type', 'extra', 'duplicate', 'short', 'bare')


def _client(work):
    """Compile the freestanding guest /init, never run it in the host namespace."""
    source = Path(__file__).with_name('volume_root.c')
    if not source.is_file() or source.is_symlink():
        raise ValueError('missing guest root consumer')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp).resolve()
        guest_build.run(d, '/usr/bin/cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-static', '-nostdlib', '-fno-stack-protector', '-ffreestanding',
                        '-fno-builtin', '-fno-pie', '-no-pie', '-Wl,-z,noexecstack',
                        '-Wl,--build-id=none', '-x', 'c', '-', '-o', 'client', data=source.read_bytes())
        binary = d / 'client'
        if binary.is_symlink() or not binary.is_file() or not 0 < binary.stat().st_size < 1 << 20:
            raise ValueError('wrong guest root client')
        return binary.read_bytes()


def _medium(work, client, *, overlay=False):
    # Even an implicit /dev or console entry would violate the one-file contract.
    files = {'/init': client}
    if overlay:
        files['/extra'] = b'unrelated archive member\n'
    data, _ = linux_control._member(files, console=False)
    return linux_control.zstd(work, data), data


def _identity(disk):
    return str(UUID(bytes=cow_media.inspect(disk).fsid))


def _refused(label, result, before, after):
    if result != vm._BAD or before != after:
        raise ValueError(f'{label}: expected rejection before /init and byte-identical media')


def _at_transition(before, after):
    start = cow_subvolume.inspect(before)
    finish = cow_subvolume.inspect(after)
    fresh = tuple(a for a in cow_media._SLOTS if a not in start.slots)[:4]
    if finish != cow_media.Snapshot(start.fsid, start.generation + 1, fresh + start.slots[4:]):
        raise ValueError('wrong @ publication or moved parent')
    allowed = [(a + delta, cow_media.LEAF) for a in fresh for delta in cow_media._STRIPES]
    allowed.extend((a, cow_media.PAGE) for a in (cow_media.PRIMARY, cow_media.SECONDARY))
    # Includes both copies of the immutable parent in the protected ranges.
    cow_media._edits(before, after, allowed)
    for owner, address in zip((1, 2, 256, 10), fresh):
        cow_media._leaf(after, start.fsid, owner, address, finish.generation)

    def parent_item(image, state):
        pos = state.slots[0] + cow_media._STRIPES[0]
        return cow_subvolume._items(image[pos:pos + cow_media.LEAF], 15)[5, 132, 0]

    if parent_item(before, start) != parent_item(after, finish):
        raise ValueError('changed top-level root item')
    return finish


def _broken_at(data, case):
    state = cow_subvolume.inspect(data)
    if case == 'top5':
        slot, key = 4, (256, 96, 2)
    elif case == 'reference':
        slot, key = 0, (5, 156, 256)
    else:
        raise ValueError('unknown @ corruption')
    # Break just one name, not the DUP agreement, header or checksum.
    address = state.slots[slot]
    base = address + cow_media._STRIPES[0]
    leaf = bytearray(data[base:base + cow_media.LEAF])
    for i in range(unpack_from('<I', leaf, 96)[0]):
        owner, kind, offset, pos, size = unpack_from('<QBQII', leaf, 101 + 25*i)
        if (owner, kind, offset) == key:
            name = 101 + pos + size - 1
            if leaf[name] != ord('@'):
                raise ValueError('missing @ name')
            leaf[name] = ord('X')
            break
    else:
        raise ValueError('missing @ item')
    leaf[:4] = pack('<I', persist_format.crc32c(leaf[32:]))
    damaged = bytearray(data)
    for delta in cow_media._STRIPES:
        base = address + delta
        damaged[base:base + cow_media.LEAF] = leaf
    result = bytes(damaged)
    if cow_media._inspect(result, split=False, at=True) != state:
        raise ValueError('unexpected change to @ graph')
    try:
        cow_subvolume.inspect(result)
    except ValueError:
        return result
    raise ValueError('invalid @ name survived profile check')


def exercise(work, loader, supervisor):
    client = _client(work)
    carrier = _medium(work, client)
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    answer = marker[31::-1] + b'\n'
    disk = cow_linux.initial(work, marker)
    fsid = _identity(disk)
    if marker in carrier[1] or answer in disk or answer in carrier[1]:
        raise ValueError('test inputs already contain the challenge or reply')

    def boot(data, selection, *, medium=carrier, designated=True):
        return vm._boot(work, loader, supervisor, medium, data,
                        volume_root=selection, designated=designated)

    result, saved = boot(disk, (fsid, 'mount'))
    vm._check(result, _NO_AUTOSAVE, b'write ' + marker + answer)
    committed = cow_media.transition(disk, saved)
    # No expected bytes are passed to the independent Linux guest. Check its
    # mount, the exact inventory and the digest of the entire input volume.
    cow_linux.verify(work, saved, {'marker': marker, 'tmpfile': answer})
    result, after = boot(saved, (fsid, 'upper'))
    vm._check(result, _NO_AUTOSAVE, b'cold ' + marker + answer)
    if saved != after:
        raise ValueError('cold read changed the generation or any volume byte')
    print('Writable /: Form fsync, independent Linux readback, cold Form:', committed.generation)

    def reject(label, data, selection, **kwargs):
        result, final = boot(data, selection, **kwargs)
        _refused(label, result, data, final)
        print('Root refused before /init, unchanged media:', label)

    for case in _BAD_OPTIONS:
        reject(case, saved, (fsid, case))
    for bit in (127, 0):
        other = str(UUID(int=UUID(fsid).int ^ (1 << bit)))
        reject(f'uuid-bit-{bit}', saved, (other, 'mount'))
    reject('designation', saved, (fsid, 'mount'), designated=False)
    reject('non-btrfs', persist_format.initial(), (fsid, 'mount'))
    reject('overlay', saved, (fsid, 'mount'), medium=_medium(work, client, overlay=True))
    for name in ('tmp', 'init'):
        clash = cow_linux.initial(work, marker, collision=name)
        reject(name, clash, (_identity(clash), 'mount'))

    reject('at-on-default', saved, (fsid, 'at'))
    del disk, saved, after, clash
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    answer = marker[31::-1] + b'\n'
    disk = cow_subvolume.initial(work, marker)
    fsid = str(UUID(bytes=cow_subvolume.inspect(disk).fsid))
    if marker in carrier[1] or answer in disk or answer in carrier[1]:
        raise ValueError('@ challenge or reply already present')
    reject('default-on-at', disk, (fsid, 'mount'))
    reject('atbad', disk, (fsid, 'atbad'))
    reject('at-uuid', disk, (str(UUID(int=UUID(fsid).int ^ 1)), 'at'))
    reject('at-designation', disk, (fsid, 'at'), designated=False)
    reject('at-non-btrfs', persist_format.initial(), (fsid, 'at'))
    for case in ('top5', 'reference'):
        reject(case, _broken_at(disk, case), (fsid, 'at'))
    result, saved = boot(disk, (fsid, 'at'))
    vm._check(result, _NO_AUTOSAVE, b'write ' + marker + answer)
    committed = _at_transition(disk, saved)
    cow_subvolume.verify(work, saved, {'marker': marker, 'tmpfile': answer})
    result, after = boot(saved, (fsid, 'atupper'))
    vm._check(result, _NO_AUTOSAVE, b'cold ' + marker + answer)
    if saved != after:
        raise ValueError('cold @ read changed the volume')
    print('Writable @: Form fsync, independent Linux readback, cold Form:', committed.generation)


class WritableRoot(unittest.TestCase):
    key = '79b49a70-e8fd-4821-be4d-1f2a03040506'

    def test_exact_options(self):
        options = boot_volume._volume_options
        self.assertEqual(options((self.key, 'mount')), 'root=UUID=' + self.key + ' rootfstype=btrfs rw')
        self.assertEqual(options((self.key, 'upper')), 'root=UUID=' + self.key.upper() + ' rootfstype=btrfs rw')
        cases = [options((self.key, k)) for k in ('mount', 'upper', *_BAD_OPTIONS)]
        self.assertEqual(len(cases), len(set(cases)))
        self.assertEqual(len(cases[0]), 66)
        self.assertIn('ro', boot_volume.root_options(self.key).split())
        self.assertNotIn('rw', boot_volume.root_options(self.key).split())

    def test_at_options(self):
        for case, key, name in (('at', self.key, '@'), ('atupper', self.key.upper(), '@'),
                                ('atbad', self.key, 'X')):
            self.assertEqual(boot_volume._volume_options((self.key, case)),
                             f'root=UUID={key} rootfstype=btrfs rootflags=subvol={name} rw')
        for case in ('@', 'at rw', 'at\n', 'subvol=@', 'at rootflags=subvol=@', 'atupper '):
            with self.assertRaises(ValueError):
                boot_volume._volume_options((self.key, case))

    def test_at_owners(self):
        # Only directory records, no image or guest operations.
        def entry(owner, offset, name):
            return pack('<QBQQHHB', owner, 132, offset, 1, 0, len(name), 2) + name

        ref = pack('<QQHc', 256, 2, 1, b'@')
        roots = {(6, 84, 2378154706): entry(5, (1 << 64) - 1, b'default'),
                 (5, 156, 256): ref, (256, 144, 5): ref}
        child = entry(256, 0, b'@')
        top = {(256, 1, 0): b'', (256, 12, 256): b'',
               (256, 84, 512897553): child, (256, 96, 2): child}
        cow_subvolume._profile(roots, top)
        for key in ((5, 156, 256), (256, 144, 5)):
            with self.assertRaises(ValueError):
                cow_subvolume._profile({**roots, key: ref[:-1] + b'X'}, top)
        for wrong in (entry(5, 0, b'@'), entry(256, 0, b'X')):
            with self.assertRaises(ValueError):
                cow_subvolume._profile(roots, {**top, (256, 96, 2): wrong})

    def test_closed_selection(self):
        for bad in (None, self.key, (self.key,), (self.key, 'mount', 1), [self.key, 'mount'],
                    (self.key.upper(), 'mount'), (str(UUID(int=0)), 'mount'), (False, 'mount'),
                    (self.key, []), (self.key, 'mount\nrw'), (self.key + ' ', 'mount')):
            with self.subTest(selection=bad), self.assertRaises(ValueError):
                boot_volume._volume_options(bad)
        for bad in (False, '', '.', '../tmp', '/init'):
            with self.subTest(collision=bad), self.assertRaises(ValueError):
                cow_linux.initial(None, b'0' * 32 + b'\n', collision=bad)

    def test_no_fallback(self):
        _refused('absent', vm._BAD, b'x', b'x')
        for reply, final in ((vm._BAD, b'y'), ((0, b'', b'', b''), b'x'),
                             ((126, b'', b'', b''), b'x')):
            with self.assertRaises(ValueError):
                _refused('absent', reply, b'x', final)


def main():
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        pkg = guest_build.kernel_build(work)
        loader, supervisor = compare._images(work, pkg)
        exercise(work, loader, supervisor)


if __name__ == '__main__':
    main()
