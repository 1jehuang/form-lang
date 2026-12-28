"""Supervised copy-on-write tests on synthetic second namespaces only.

Invoke as a module to build once and run the real TCG boots. Unittest
collection runs only the isolated byte, command, and transcript controls.
"""
from hashlib import sha256
import os
from pathlib import Path
import secrets
from struct import pack
import tempfile
import unittest

if __package__:
    from . import arch_userspace, compare, cow_faults, cow_linux, cow_media, guest_build
    from . import cow_project, cow_sectors, cow_tree, cow_tree_faults, cow_workspace, journal_guest, sector_faults
    from . import cow_attrs_linux, link_layout
    from . import test_persist_media as vm
else:
    import arch_userspace, compare, cow_faults, cow_linux, cow_media, guest_build
    import cow_project, cow_sectors, cow_tree, cow_tree_faults, cow_workspace, journal_guest, sector_faults
    import cow_attrs_linux, link_layout
    import test_persist_media as vm


_WRITE = br'''test -d /persist
/usr/bin/cat /persist/marker
printf 'hello linux!\n' > /persist/marker
/usr/bin/cat /new > /persist/second
: > /persist/empty
printf 'FORM COW PREPARED\n'
'''
_PREPARED = b'FORM COW PREPARED\n'
_READ = br'''test -f /persist/empty
test ! -s /persist/empty
/usr/bin/cat /persist/marker /persist/second
'''
_REPLACE = _READ + br'''/usr/bin/rm /persist/empty
/usr/bin/cat /replacement > /persist/second
'''
_MARKER = b'hello linux!\n'


def _archive(work, script, *absent, **extra):
    files = arch_userspace._files(('/bin/sh', '/usr/bin/cat', '/usr/bin/rm'))
    medium = compare.carrier('persistent', {**files, '/init': vm._SHELL + script, **extra}, work)
    if any(not secret or secret in medium[1] for secret in absent):
        raise ValueError('recovery archive contains expected data')
    return medium


def _unchanged(work, loader, flat, medium, data, code, output):
    result, final = vm._boot(work, loader, flat, medium, data)
    if code is None:
        if result != vm._BAD:
            raise ValueError(f'bad tree not refused before init: {result[0]}')
    else:
        vm._check(result, code, output)
    if final != data:
        raise ValueError('a failed or rejected boot wrote to the test filesystem')


def _save_client(work, kind='tmpfile'):
    """Build the userspace consumer only. Never execute it on the host."""
    sources = {'tmpfile': 'cow_tmpfile.c', 'mount': 'cow_mount.c',
               'swap': 'cow_dirswap.c', 'rename': 'cow_rename.c', 'attrs': 'cow_attrs.c'}
    source = Path(__file__).with_name(sources[kind])
    if not source.is_file() or source.is_symlink():
        raise ValueError(f'missing userspace client {source.name}')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp).resolve()
        guest_build.run(d, '/usr/bin/cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-x', 'c', '-', '-o', 'save-report', data=source.read_bytes())
        image = d / 'save-report'
        if image.is_symlink() or not image.is_file() or not 0 < image.stat().st_size < 1 << 20:
            raise ValueError(f'bad userspace client {source.name}')
        return image.read_bytes()


def _full_catalog(before, after):
    state = cow_media.transition(before, after)
    leaf = cow_media._leaf(after, state.fsid, 5, state.slots[2], state.generation)
    items = cow_sectors._items(leaf)
    # Root + self-reference, then inode, ref, name, index and data for each file.
    if len(items) != 162 or sum(k[1] == 96 for k in items) != 32:
        raise ValueError('incomplete full-directory publication')
    if cow_sectors._files(items, state.generation):
        raise ValueError('expected only inline entries')
    return state


def catalog(work, loader, flat):
    """Reach both the record and key limits, then edit a full directory cold."""
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    initial = cow_linux.initial(work, marker)
    rows = {'marker': marker}
    writes = []
    for i in range(31):
        name, value = f'f{i:02d}', secrets.token_hex(16)
        rows[name] = (value + '\n').encode('ascii')
        writes.append(f"printf '%s\\n' {value} > /persist/{name}\n".encode('ascii'))
    writer = _archive(work, b''.join(writes), marker)
    result, first = vm._boot(work, loader, flat, writer, initial)
    vm._check(result, 0, b'')
    first_state = _full_catalog(initial, first)

    # Read every old value before changing the final slot, without any of
    # those values in the new initramfs. Keep argv small on both kernels.
    paths = [b'/persist/' + name.encode('ascii') for name in rows]
    read = b''.join(b'/usr/bin/cat ' + b' '.join(paths[i:i+8]) + b'\n'
                    for i in range(0, len(paths), 8))
    replacement = secrets.token_hex(16).encode('ascii') + b'\n'
    edit = _archive(work, read + b'/usr/bin/cat /new > /persist/f30\n',
                    *rows.values(), **{'/new': replacement})
    result, after = vm._boot(work, loader, flat, edit, first)
    vm._check(result, 0, b''.join(rows.values()))
    state = _full_catalog(first, after)
    rows['f30'] = replacement
    cow_linux.verify(work, after, rows)

    overflow = _archive(work, b"printf x > /persist/f31\nprintf 'FORM COW PREPARED\\n'\n",
                        *rows.values())
    _unchanged(work, loader, flat, overflow, after, 126, _PREPARED)
    print('32 files and 162 keys, replacement, 33rd not committed:', first_state.generation,
          state.generation, sha256(after).hexdigest(), flush=True)


def mounted(work, loader, flat):
    """Resolve the attachment by path, by open file, and in the mount namespace."""
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    zero = cow_linux.initial(work, marker)
    clients = {'/bin/check-mount': _save_client(work, 'mount'),
               '/bin/check-swap': _save_client(work, 'swap')}
    # The mount client first verifies the marker-only inventory. Run both
    # checks in one guest and require complete rollback after exit 7.
    reader = _archive(work, b'/bin/check-mount\n/bin/check-swap\n/usr/bin/cat /persist/marker\nexit 7\n',
                      marker, **clients)
    _unchanged(work, loader, flat, reader, zero, 7, b'FORM BTRFS MOUNT OK\nFORM DIRSWAP OK\n' + marker)
    print('Persistent mount, quota, crossing, directory limits and open descriptors:',
          sha256(zero).hexdigest(), flush=True)


def rename(work, loader, flat):
    """Reject an overlong move without losing the old names; recover exact fits."""
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    zero = cow_linux.initial(work, marker)
    writer = _archive(work, b'/bin/check-rename\n', marker,
                      **{'/bin/check-rename': _save_client(work, 'rename')})
    result, after = vm._boot(work, loader, flat, writer, zero)
    vm._check(result, 0, b'FORM RENAME OK\n')
    state = cow_media.transition(zero, after)

    # No writer or challenge in this boot. Use one directory change rather
    # than placing both 2,047-byte names on a single command line.
    prefix = (b'a' * 255 + b'/') * 7
    leaf = b'r' * 251
    read = (b'/usr/bin/cat /persist/marker\ncd /persist/' + prefix[:-1] +
            b'\n/usr/bin/cat fff/' + leaf + b'\n/usr/bin/cat dst/' + leaf + b'\nexit 7\n')
    reader = _archive(work, read, marker)
    _unchanged(work, loader, flat, reader, after, 7, marker + b'FT')
    cow_tree.verify_renamed(work, after, marker)
    print('Rename of a file and a populated directory at the path limit:', state.generation,
          sha256(after).hexdigest(), flush=True)


def _attr_items(items, generation, value, *, edited):
    # Resolve live owners by their root backreferences, not by inode order.
    refs = [(body[10:], ino) for (ino, kind, parent), body in items.items()
            if kind == 12 and parent == 256 and ino != 256]
    owners = dict(refs)
    if len(refs) != 3 or set(owners) != {b'marker', b'desk', b'report'} or len(set(owners.values())) != 3:
        raise ValueError('unexpected attribute owners')
    attrs = [(b'desk', b'user.project', value), (b'report', b'user.note', value),
             (b'report', b'user.raw', bytes([0, 1, 255, 10]))]
    if not edited:
        attrs.append((b'report', b'user.empty', b''))
    _packed_attrs(items, generation, owners, attrs)


def _packed_attrs(items, generation, owners, attrs):
    wanted = {}
    for owner, name, raw in attrs:
        key = owners[owner], 24, link_layout._hash(name)
        wanted[key] = pack('<17xQHHB', generation, len(raw), len(name), 8) + name + raw
    if len(wanted) != len(attrs) or {k: v for k, v in items.items() if k[1] == 24} != wanted:
        raise ValueError('unexpected packed Btrfs attributes')


def attributes(work, loader, flat, client, *, linux_first=False):
    """Check two publications with fresh Form boots and independent Linux readers."""
    marker, first, second = [secrets.token_hex(16).encode('ascii') + b'\n' for _ in range(3)]
    if len({marker, first, second}) != 3:
        raise ValueError('duplicate attribute challenges')
    client = {'/bin/check-attrs': client}

    def cold(after, again, value):
        # The reader contains neither challenge nor the original marker. A
        # nonzero exit also checks that this boot didn't rewrite the disk.
        script = b'/usr/bin/cat /persist/marker\n/bin/check-attrs ' + again + b'\nexit 7\n'
        reader = _archive(work, script, marker, first, second, **client)
        _unchanged(work, loader, flat, reader, after, 7, marker + value)

    if linux_first:
        disk = cow_attrs_linux.create(work, marker, first)
        cold(disk, b'read', first)
        print('Cold Form read of Linux attributes:', sha256(disk).hexdigest(), flush=True)
    else:
        disk = cow_linux.initial(work, marker)
    stages = [(True, second, first)]
    if not linux_first:
        stages.insert(0, (False, first, second))
    for edited, value, absent in stages:
        mode, again = (b'edit', b'verify') if edited else (b'write', b'read')
        writer = _archive(work, b'/bin/check-attrs ' + mode + b'\n', marker, absent,
                          **client, **{'/etc/form-attribute': value})
        result, after = vm._boot(work, loader, flat, writer, disk)
        vm._check(result, 0, b'')
        state = cow_media.transition(disk, after)
        block = cow_media._leaf(after, state.fsid, 5, state.slots[2], state.generation)
        _attr_items(cow_sectors._items(block), state.generation, value, edited=edited)
        cold(after, again, value)
        cow_attrs_linux.verify(work, after, marker, value, edited=edited)
        print('Recovered user attributes:', mode.decode(), state.generation,
              sha256(after).hexdigest(), flush=True)
        disk = after


def _limit_items(items, epoch, files, value):
    # Thirty-two nonempty files, not empty inodes: each contributes five
    # keys. The largest attribute needs a separate, smaller catalog.
    refs = [(raw[10:], ino) for (ino, kind, parent), raw in items.items()
            if kind == 12 and parent == 256 and ino != 256]
    owners = dict(refs)
    if (len(refs) != len(files) or len(set(owners.values())) != len(files) or
            set(owners) != {f.encode() for f in files} or b'marker' not in owners or
            (len(files), len(value), len(items)) not in ((1, 4096, 15), (32, 33, 170)) or
            any(sum(key[1] == kind for key in items) != len(files) for kind in (84, 96, 108)) or
            cow_sectors._files(items, epoch) or
            any(items.get((owners[name.encode()], 108, 0), b'')[21:] != content
                for name, content in files.items())):
        raise ValueError('unexpected packed catalog')
    attrs = [(b'marker', b'user.' + bytes([97 + i]), bytes([i])) for i in range(7)]
    attrs.append((b'marker', b'user.' + b'x' * 250, value))
    _packed_attrs(items, epoch, owners, attrs)


def attribute_limits(work, loader, flat, client):
    marker, small = [secrets.token_hex(16).encode('ascii') + b'\n' for _ in range(2)]
    large = secrets.token_bytes(4096)
    if marker == small or marker in large or small in large:
        raise ValueError('duplicate capacity challenges')
    disk = cow_linux.initial(work, marker)
    files = {'marker': marker}
    for op, value, absent in [(b'maximum', large, small), (b'packed', small, large)]:
        writes = []
        if op == b'packed':
            for i in range(31):
                name = f'f{i:02d}'
                files[name] = name.encode()
                writes.append(f'printf {name} > /persist/{name}\n'.encode())
        cmd = b'/bin/check-attrs ' + op
        probe = {'/bin/check-attrs': client}
        writer = _archive(work, b''.join(writes) + cmd + b'\n', marker, absent,
                          **probe, **{'/etc/form-attribute': value})
        result, after = vm._boot(work, loader, flat, writer, disk)
        vm._check(result, 0, b'')
        state = cow_media.transition(disk, after)
        leaf = cow_media._leaf(after, state.fsid, 5, state.slots[2], state.generation)
        items = cow_sectors._items(leaf)
        _limit_items(items, state.generation, files, value)
        reader = _archive(work, b'/usr/bin/cat /persist/marker\n' + cmd + b'-read\nexit 7\n',
                          marker, small, large, **probe)
        _unchanged(work, loader, flat, reader, after, 7, marker + value)
        cow_attrs_linux.capacity(work, after, files, value)
        print('Eight attributes: files, keys, value bytes, generation, disk:', len(files),
              len(items), len(value), state.generation, sha256(after).hexdigest(), flush=True)
        disk = after


def temporary(work, loader, flat):
    """An initially unlinked save, a busy destination, a retry and a discarded file."""
    marker, token = (secrets.token_hex(16).encode('ascii') + b'\n' for _ in range(2))
    zero = cow_linux.initial(work, marker)
    client = _save_client(work)
    cow_linux._temporary(work, zero, client, marker, token)
    writer = _archive(work, b'/bin/save-report\n', marker,
                      **{'/bin/save-report': client, '/token': token})
    result, after = vm._boot(work, loader, flat, writer, zero)
    vm._check(result, 0, b'FORM TMPFILE OK\n')
    state = cow_media.transition(zero, after)
    cold = _archive(work, b'/usr/bin/cat /persist/marker /persist/report\nexit 7\n', marker, token)
    _unchanged(work, loader, flat, cold, after, 7, marker + token)
    cow_linux.verify(work, after, {'marker': marker, 'report': token})
    print('Unnamed creation, retry, publish and discard:', state.generation,
          sha256(after).hexdigest(), flush=True)


def save(work, loader, flat):
    token = secrets.token_hex(16).encode('ascii') + b'\n'
    # The original answer is in a Linux-produced inline extent only. The
    # new random payload spans the maximum supported inline length.
    zero = cow_linux.initial(work, token)
    payload = secrets.token_bytes(2048)
    writer = _archive(work, _WRITE, token, **{'/new': payload})
    result, first = vm._boot(work, loader, flat, writer, zero)
    vm._check(result, 0, token + _PREPARED)
    snap = cow_media.transition(zero, first)
    print('Form Btrfs commit', snap.generation, sha256(first).hexdigest(), flush=True)
    cow_linux.verify(work, first, {'marker': _MARKER, 'second': payload, 'empty': b''})
    return first, payload


def replace(work, loader, flat, first, payload):
    updated = secrets.token_hex(16).encode('ascii') + b'\n'
    rewrite = _archive(work, _REPLACE, payload, **{'/replacement': updated})
    result, second = vm._boot(work, loader, flat, rewrite, first)
    vm._check(result, 0, _MARKER + payload)
    snap = cow_media.transition(first, second)
    print('Cold replace and unlink', snap.generation, sha256(second).hexdigest(), flush=True)
    cow_linux.verify(work, second, {'marker': _MARKER, 'second': updated})
    abort = _archive(work, br'''test ! -e /persist/empty
/usr/bin/cat /persist/second
printf 'not committed\n' > /persist/marker
exit 7
''', updated)
    _unchanged(work, loader, flat, abort, second, 7, updated)
    oversize = _archive(work, br'''/usr/bin/cat /too-large > /persist/second
printf 'FORM COW PREPARED\n'
''', updated, **{'/too-large': secrets.token_bytes(cow_sectors.LIMIT + 1)})
    _unchanged(work, loader, flat, oversize, second, 126, _PREPARED)
    print('Abort and oversized file preserved generation', snap.generation, flush=True)


def exchange(work, loader, flat, first, payload):
    """Linux reads, replies and unlinks; a cold Form boot reads and writes back."""
    edited, reply = cow_linux.edit(work, first, payload)
    updated = secrets.token_hex(16).encode('ascii') + b'\n'
    if updated in edited:
        raise ValueError('Linux image contains the replacement')
    medium = _archive(work, br'''test ! -e /persist/empty
/usr/bin/cat /persist/marker /persist/reply /persist/second
/usr/bin/rm /persist/reply
/usr/bin/cat /replacement > /persist/marker
''', reply, payload, **{'/replacement': updated})
    result, final = vm._boot(work, loader, flat, medium, edited)
    vm._check(result, 0, b'changed by linux\n' + reply + payload)
    snap = cow_media.transition(edited, final)
    cow_linux.verify(work, final, {'marker': updated, 'second': payload})
    print('Linux reply, cold Form rewrite and Linux check:', snap.generation,
          sha256(final).hexdigest(), flush=True)


_OWNER_STAT = br'''/usr/bin/stat -c '%n %u:%g' /persist/profile /persist/profile/cache /persist/profile/cache/value /persist/profile/current /persist/run/value
/usr/bin/stat -L -c '%n %u:%g' /persist/profile/current
'''
_OWNER_ROWS = b'''/persist/profile 1000:100
/persist/profile/cache 0:81
/persist/profile/cache/value 70000:80000
/persist/profile/current 1001:1002
/persist/run/value 0:0
/persist/profile/current 70000:80000
'''


def tree(work, loader, flat):
    """Linux creates a child before its parent. Check both directions by path."""
    token = secrets.token_hex(16).encode('ascii') + b'\n'
    initial = cow_tree.populate(work, token)
    final, update, reader = _edit_tree(work, loader, flat, initial, token, owned=False)
    for name in cow_tree_faults.CASES:
        damaged = cow_tree_faults.damage(initial, name)
        _unchanged(work, loader, flat, reader, damaged, None, b'')
        print('Refused CRC-repaired nested tree:', name, flush=True)
    return final, update


def owned_tree(work, loader, flat):
    """Retain numeric owners through a write via a differently owned symlink."""
    token = secrets.token_hex(16).encode('ascii') + b'\n'
    initial = cow_tree.populate_owned(work, token)
    final, update, _ = _edit_tree(work, loader, flat, initial, token, owned=True)
    full = secrets.token_bytes(2 << 20)
    assigned = _reassign_tree(work, loader, flat, final, update, update=full)
    exchanged = _exchange_tree(work, loader, flat, assigned, full)
    _swap_directories(work, loader, flat, exchanged, full)


def _edit_tree(work, loader, flat, initial, token, *, owned):
    reply = cow_tree.answer(token)
    update = secrets.token_bytes(2048)
    if update in initial:
        raise ValueError('replacement already on disk')
    write = br'''test -L /persist/profile/current
test -d /persist/run/empty
/usr/bin/cat /persist/profile/current /persist/profile/answer /persist/run/value
/usr/bin/cat /new > /persist/profile/current
/usr/bin/rm /persist/profile/answer
/usr/bin/rmdir /persist/run/empty
/usr/bin/mkdir /persist/run/session
/usr/bin/ln -s ../../profile/current /persist/run/session/latest
printf 'new child\n' > /persist/run/session/value
'''
    tools = arch_userspace._files(('/usr/bin/mkdir', '/usr/bin/rmdir', '/usr/bin/ln'))
    probe, rows = (_OWNER_STAT, _OWNER_ROWS) if owned else (b'', b'')
    stat = arch_userspace._files(('/usr/bin/stat',)) if owned else {}
    tools.update(stat)
    writer = _archive(work, probe + write + probe, token, reply, **tools, **{'/new': update})
    result, final = vm._boot(work, loader, flat, writer, initial)
    vm._check(result, 0, rows + token + reply + b'sibling\n' + rows)
    snap = cow_media.transition(initial, final)
    verify = cow_tree.verify_owned if owned else cow_tree.verify
    verify(work, final, update)
    read = br'''test ! -e /persist/profile/answer
test ! -e /persist/run/empty
test -L /persist/run/session/latest
/usr/bin/cat /persist/run/session/latest /persist/run/value /persist/run/session/value
exit 7
'''
    reader = _archive(work, probe + read, update, token, reply, **stat)
    _unchanged(work, loader, flat, reader, final, 7, rows + update + b'sibling\nnew child\n')
    print('Linux tree, Form link write, Linux mount and cold Form recovery:',
          'mixed owners' if owned else 'root owners', snap.generation,
          sha256(final).hexdigest(), flush=True)
    return final, update, reader


_REASSIGNED_STAT = _OWNER_STAT + br'''/usr/bin/stat -c '%n %u:%g' /persist/run/session /persist/run/session/value /persist/run/session/latest
'''
_REASSIGNED_ROWS = b'''/persist/profile 1000:166
/persist/profile/cache 0:81
/persist/profile/cache/value 70001:80001
/persist/profile/current 1002:1003
/persist/run/value 0:0
/persist/profile/current 70001:80001
/persist/run/session 1234:90
/persist/run/session/value 65537:65539
/persist/run/session/latest 0:0
'''


def _reassign_tree(work, loader, flat, before, previous, *, update=None):
    """Exercise numeric guest ownership and one whole regular extent on the same volume."""
    if update is None:
        update = secrets.token_bytes(2 << 20)
    if type(update) is not bytes or len(update) != 2 << 20:
        raise ValueError('expected a 2 MiB extent update')
    digest = sha256(update).hexdigest().encode('ascii')
    if update in before or digest in before:
        raise ValueError('test volume already contains the answer')
    # Run only inside this Form guest. Numeric arguments select a single
    # field, both fields, the target of a symlink, and the link itself.
    change = br'''/usr/bin/cat /persist/run/session/latest
/usr/bin/cat /replacement > /persist/run/session/latest
/usr/bin/chown :+166 /persist/profile
/usr/bin/chown +70001 /persist/profile/current
/usr/bin/chown :+80001 /persist/profile/cache/value
/usr/bin/chown -h +1002:+1003 /persist/profile/current
/usr/bin/chown +1234:+90 /persist/run/session
/usr/bin/chown +65537:+65539 /persist/run/session/value
'''
    tools = arch_userspace._files(('/usr/bin/stat', '/usr/bin/chown'))
    writer = _archive(work, _OWNER_STAT + change + _REASSIGNED_STAT, previous,
                      **tools, **{'/replacement': update})
    result, after = vm._boot(work, loader, flat, writer, before)
    vm._check(result, 0, _OWNER_ROWS + previous + _REASSIGNED_ROWS)
    snap = cow_sectors.transition(before, after)
    _full_extent(after, update)
    read = b'/usr/bin/sha256sum /persist/run/session/latest\nexit 7\n'
    tools = arch_userspace._files(('/usr/bin/stat', '/usr/bin/sha256sum'))
    cold = _archive(work, _REASSIGNED_STAT + read, previous, update, digest, **tools)
    rows = _REASSIGNED_ROWS + digest + b'  /persist/run/session/latest\n'
    _unchanged(work, loader, flat, cold, after, 7, rows)
    cow_tree.verify_reassigned(work, after, update)
    print('Guest owner changes, legacy 2 MiB run, cold Form and Linux:',
          snap.generation, sha256(after).hexdigest(), flush=True)
    return after


def _full_extent(after, update):
    run = cow_sectors.sectors(after)
    if len(run) != 1:
        raise ValueError('expected one regular extent')
    address, allocated, _, size = run[0]
    if (size != len(update) or allocated != size or after[address:address + size] != update):
        raise ValueError('regular extent does not match replacement')


_EXCHANGED_ROWS = b'''/persist/profile 1000:166
/persist/profile/cache 0:81
/persist/profile/cache/value 65537:65539
/persist/profile/current 1002:1003
/persist/run/value 0:0
/persist/profile/current 65537:65539
/persist/run/session 1234:90
/persist/run/session/value 70001:80001
/persist/run/session/latest 0:0
'''


def _exchanged_digests(update):
    return (sha256(b'new child\n').hexdigest().encode('ascii') + b'  /persist/run/session/latest\n' +
            sha256(update).hexdigest().encode('ascii') + b'  /persist/run/session/value\n')


def _exchange_tree(work, loader, flat, before, update):
    """Use the guest's actual GNU mv. No copy/unlink fallback is acceptable."""
    if type(update) is not bytes or len(update) != 2 << 20 or update not in before:
        raise ValueError('expected the previous full extent')
    digests = _exchanged_digests(update)
    expected = _EXCHANGED_ROWS + digests
    move = (b'/usr/bin/mv --exchange --no-copy -T /persist/profile/cache/value '
            b'/persist/run/session/value\n')
    read = _REASSIGNED_STAT + b'/usr/bin/sha256sum /persist/run/session/latest /persist/run/session/value\n'
    # Recovery inputs may not supply the contents or either checksum.
    absent = (update, b'new child\n', *(line[:64] for line in digests.splitlines()))
    tools = ('/usr/bin/stat', '/usr/bin/sha256sum')
    writer = _archive(work, _REASSIGNED_STAT + move + read, *absent,
                      **arch_userspace._files((*tools, '/usr/bin/mv')))
    result, after = vm._boot(work, loader, flat, writer, before)
    vm._check(result, 0, _REASSIGNED_ROWS + expected)
    snap = cow_sectors.transition(before, after)
    _full_extent(after, update)
    cold = _archive(work, read + b'exit 7\n', *absent, **arch_userspace._files(tools))
    _unchanged(work, loader, flat, cold, after, 7, expected)
    cow_tree.verify_exchanged(work, after, update)
    print('Exchanged two files across directories, cold Form and Linux:',
          snap.generation, sha256(after).hexdigest(), flush=True)
    return after


_SWAPPED_STAT = _REASSIGNED_STAT.replace(b'/persist/run/session/latest', b'/persist/profile/cache/latest')
_SWAPPED_ROWS = b"""/persist/profile 1000:166
/persist/profile/cache 1234:90
/persist/profile/cache/value 70001:80001
/persist/profile/current 1002:1003
/persist/run/value 0:0
/persist/profile/current 70001:80001
/persist/run/session 0:81
/persist/run/session/value 65537:65539
/persist/profile/cache/latest 0:0
"""


def _swap_directories(work, loader, flat, before, update):
    """Use the guest's actual GNU mv. No copy/unlink fallback is acceptable."""
    if type(before) is not bytes or type(update) is not bytes or len(update) != 2 << 20 or update not in before:
        raise ValueError('expected the previous full extent')
    large = sha256(update).hexdigest().encode('ascii')
    small = sha256(b'new child\n').hexdigest().encode('ascii')
    digests = (large + b'  /persist/profile/cache/value\n' + small + b'  /persist/run/session/value\n' +
               large + b'  /persist/profile/cache/latest\n')
    expected = _SWAPPED_ROWS + b'../../profile/current\n' + digests
    move = b'/usr/bin/mv --exchange --no-copy -T /persist/profile/cache /persist/run/session\n'
    read = _SWAPPED_STAT + br"""test ! -e /persist/run/session/latest
test ! -L /persist/run/session/latest
/usr/bin/readlink /persist/profile/cache/latest
/usr/bin/sha256sum /persist/profile/cache/value /persist/run/session/value /persist/profile/cache/latest
"""
    # Recovery inputs may not supply the contents or either checksum.
    absent = (update, b'new child\n', *(line[:64] for line in digests.splitlines()))
    tools = ('/usr/bin/readlink', '/usr/bin/stat', '/usr/bin/sha256sum')
    writer = _archive(work, _REASSIGNED_STAT + move + read, *absent,
                      **arch_userspace._files((*tools, '/usr/bin/mv')))
    result, after = vm._boot(work, loader, flat, writer, before)
    vm._check(result, 0, _EXCHANGED_ROWS + expected)
    snap = cow_sectors.transition(before, after)
    _full_extent(after, update)
    cold = _archive(work, read + b'exit 7\n', *absent, **arch_userspace._files(tools))
    _unchanged(work, loader, flat, cold, after, 7, expected)
    cow_tree.verify_swapped(work, after, update)
    print('Exchanged populated directories, cold Form and Linux:',
          snap.generation, sha256(after).hexdigest(), flush=True)
    return after


_PAIR = br'''test -L /persist/run/session/latest
test -L /persist/profile/current
/usr/bin/cat /persist/run/session/latest /persist/run/value
'''


def _replace_pair(work, loader, flat, before, old, new):
    """Move to a disjoint run, or drop the last one. Check both cold readers."""
    if any(data in before for data in new):
        raise ValueError('test volume already contains an answer')
    script = _PAIR + br'''/usr/bin/cat /one > /persist/run/session/latest
/usr/bin/cat /two > /persist/run/value
'''
    write = _archive(work, script, *old, **{'/one': new[0], '/two': new[1]})
    result, after = vm._boot(work, loader, flat, write, before)
    vm._check(result, 0, b''.join(old))
    snap = cow_sectors.transition(before, after)
    # Validate by file size rather than guessing the inode order. The Linux
    # inventory below independently associates each payload with its path.
    regular = sorted((len(v), v) for v in new if len(v) > 2048)
    run = sorted((size, after[address:address + size])
                 for address, _, _, size in cow_sectors.sectors(after))
    if run != regular:
        raise ValueError('regular sectors do not contain the replacement')
    allocation = sum((size + 4095) & -4096 for size, _ in regular)
    archive = cow_linux._control(cow_linux._START + cow_tree._LIST, ('/usr/bin/readlink',))
    if any(data in archive for data in new):
        raise ValueError('Linux reader contains the answer')
    rows = cow_tree._rows(new[0], initial=False, sibling=new[1])
    cow_linux._check_image(work, after, archive, rows, data_bytes=allocation)
    cold = _archive(work, _PAIR + b'exit 7\n', *new)
    _unchanged(work, loader, flat, cold, after, 7, b''.join(new))
    print('Btrfs pair: generation, file sizes, allocation, disk digest:', snap.generation,
          tuple(map(len, new)), allocation, sha256(after).hexdigest(), flush=True)
    return after


def extents(work, loader, flat, initial, update):
    """Grow through a symlink, replace two extents, and return to inline data."""
    one = (secrets.token_bytes(8251), secrets.token_bytes(73))
    first = _replace_pair(work, loader, flat, initial, (update, b'sibling\n'), one)
    reader = _archive(work, _PAIR + b'exit 7\n', *one)
    for name in sector_faults.FAULTS:
        broken = sector_faults.damage(first, name)
        try:
            cow_sectors.sectors(broken)
        except ValueError:
            pass
        else:
            raise ValueError(f'unnoticed sector corruption: {name}')
        _unchanged(work, loader, flat, reader, broken, None, b'')
        print('Rejected before /init:', name, flush=True)
    two = (secrets.token_bytes(131072), secrets.token_bytes(2049))
    edited, reply = cow_tree.rewrite(work, first, *one)
    old = (reply, one[1])
    second = _replace_pair(work, loader, flat, edited, old, two)
    small = (secrets.token_bytes(2048), secrets.token_bytes(41))
    _replace_pair(work, loader, flat, second, two, small)


def interrupted(work, loader, flat, first, payload, cut):
    if cut not in ('cow-primary', 'cow-secondary', 'cow-flush'):
        raise ValueError('unknown Btrfs cut')
    updated = secrets.token_bytes(47)
    attempt = _archive(work, br'''/usr/bin/cat /new > /persist/second
printf 'FORM COW PREPARED\n'
''', payload, **{'/new': updated})
    result, partial = vm._boot(work, loader, flat, attempt, first, scenario=cut)
    vm._check(result, 126, _PREPARED)
    snap = cow_media.transition(first, partial, cut=cut)
    readback = _archive(work, _READ + b'exit 7\n', payload, updated)
    if cut == 'cow-primary':
        # Both roots are individually intact but disagree. Don't recover
        # silently by guessing which of the two generations the user saw.
        _unchanged(work, loader, flat, readback, partial, None, b'')
        print('Refused split superblocks after EIO', cut, flush=True)
    else:
        _unchanged(work, loader, flat, readback, partial, 7, _MARKER + payload)
        print('Recovered old Btrfs generation after EIO', cut, snap.generation, flush=True)


def reject(work, loader, flat, first):
    reader = _archive(work, b'echo SHOULD-NOT-RUN\nexit 7\n')
    for name in cow_faults.CASES:
        _unchanged(work, loader, flat, reader, cow_faults.fault(first, name), None, b'')
        print('Refused CRC-repaired graph:', name, flush=True)


def live_sync(work, loader, flat):
    """Independent mount between an explicit service sync and cold recovery."""
    original = compare.init_files(arch_userspace.files())
    answer = secrets.token_hex(16)
    token = (answer + '\n').encode('ascii')
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    zero = cow_linux.initial(work, marker)
    if token in zero:
        raise ValueError('initial Btrfs image contains the challenge')
    first, saved = vm.service_boot(work, loader, flat, zero, original, answer, True)
    snap = cow_media.transition(zero, first)
    cow_linux.verify(work, first, {'marker': marker, 'token': token})
    _, recovered = vm.service_boot(work, loader, flat, first, original, answer, False)
    print('Btrfs service sync, Linux mount and fresh recovery:', snap.generation,
          saved['after_cs'], recovered['after_cs'], sha256(first).hexdigest(), flush=True)


def exercise(work, loader, flat):
    mounted(work, loader, flat)
    cow_workspace.exercise(work, loader, flat)
    rename(work, loader, flat)
    client = _save_client(work, 'attrs')
    attributes(work, loader, flat, client)
    attributes(work, loader, flat, client, linux_first=True)
    attribute_limits(work, loader, flat, client)
    catalog(work, loader, flat)
    temporary(work, loader, flat)
    first, payload = save(work, loader, flat)
    replace(work, loader, flat, first, payload)
    exchange(work, loader, flat, first, payload)
    for cut in ('cow-secondary', 'cow-primary', 'cow-flush'):
        interrupted(work, loader, flat, first, payload, cut)
    reject(work, loader, flat, first)
    extents(work, loader, flat, *tree(work, loader, flat))
    owned_tree(work, loader, flat)
    live_sync(work, loader, flat)
    cow_project.exercise(work, loader, flat)
    journal_guest.btrfs(work, loader, flat)


class CowControls(unittest.TestCase):
    def test_no_paths_or_cross_format(self):
        for bad in ('/dev/vda', Path('volume'), bytes(512), None):
            with self.assertRaises(ValueError):
                cow_media.inspect(bad)
            with self.assertRaises(ValueError):
                vm._boot(None, None, None, None, bad, scenario='cow-primary')
        with self.assertRaisesRegex(ValueError, 'cross-format'):
            vm._boot(None, None, None, None, vm.persist_format.initial(), scenario='cow-flush')
        with self.assertRaises(ValueError):
            cow_linux.initial(None, b'not a marker')

    def test_fault_selection(self):
        for cut, tail in [('cow-primary', 'sector = "128"'), ('cow-secondary', 'sector = "131072"'),
                          ('cow-flush', 'once = "on"')]:
            with tempfile.TemporaryDirectory() as tmp:
                cmd = vm._command(designated=True)
                original = cmd.copy()
                vm._disturb(Path(tmp), cmd, cut)
                self.assertEqual([x for x, y in zip(cmd, original) if x != y], [
                    'file=blkdebug:eio.conf:persist.raw,format=raw,if=none,id=data,cache=writethrough'])
                self.assertEqual(cmd[len(original):], list(vm._FLUSH_TRACE) if cut == 'cow-flush' else [])
                event = 'flush_to_disk' if cut == 'cow-flush' else 'write_aio'
                self.assertEqual((Path(tmp) / 'eio.conf').read_text().splitlines(),
                                 ['[inject-error]', f'event = "{event}"', 'errno = "5"', tail])
                with self.assertRaises(FileExistsError):
                    vm._disturb(Path(tmp), original, cut)

    def test_receipt(self):
        expected = cow_linux._expected({'marker': b'fresh\n'})
        lines = [b'Linux version ' + os.uname().release.encode() + b' build',
                 b'found 163840 bytes used, no error found', b'BTRFS CHECK OK', b'BTRFS FILES',
                 *expected, b'BTRFS END', b'FORM CONTROL DONE']
        cow_linux._receipt(b'\r\n'.join(lines), expected)
        for index in range(len(lines)):
            changed = lines.copy()
            changed[index] = b'unknown'
            with self.assertRaises(ValueError):
                cow_linux._receipt(b'\n'.join(changed), expected)
        with self.assertRaises(ValueError):
            cow_linux._receipt(b'\n'.join(lines * 2), expected)
        for files in ({}, {'../marker': b''}, {'file': bytes(2049)}):
            with self.assertRaises(ValueError):
                cow_linux._expected(files)

    def test_changed_ranges(self):
        data = b'AAAABBBBCCCC'
        cow_media._edits(data, b'AAAA....CCCC', [(4, 4)])
        for changed in (b'aAAABBBBCCCC', b'AAAABBBBCCCc'):
            with self.assertRaises(ValueError):
                cow_media._edits(data, changed, [(4, 4)])
        with self.assertRaises(ValueError):
            cow_media._edits(data, data, [(4, 2), (5, 3)])


def main():
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        pkg = guest_build.kernel_build(work)
        loader, flat = compare._images(work, pkg)
        exercise(work, loader, flat)


if __name__ == '__main__':
    main()
