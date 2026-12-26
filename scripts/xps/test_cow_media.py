"""Supervised copy-on-write tests on synthetic second namespaces only.

Invoke as a module to build once and run the real TCG boots. Unittest
collection runs only the isolated byte, command, and transcript controls.
"""
from hashlib import sha256
import os
from pathlib import Path
import secrets
import tempfile
import unittest

if __package__:
    from . import arch_userspace, compare, cow_faults, cow_linux, cow_media, guest_build
    from . import cow_sectors, cow_tree, cow_tree_faults, journal_guest, sector_faults
    from . import test_persist_media as vm
else:
    import arch_userspace, compare, cow_faults, cow_linux, cow_media, guest_build
    import cow_sectors, cow_tree, cow_tree_faults, journal_guest, sector_faults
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
''', updated, **{'/too-large': secrets.token_bytes((2 << 20) + 1)})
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
    _reassign_tree(work, loader, flat, final, update)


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


def _reassign_tree(work, loader, flat, before, previous):
    """Exercise numeric guest ownership and one whole regular extent on the same volume."""
    update = secrets.token_bytes(2 << 20)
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
    run = cow_sectors.sectors(after)
    if len(run) != 1:
        raise ValueError('expected one regular extent')
    address, allocated, _, size = run[0]
    if (size != len(update) or allocated != size or after[address:address + size] != update):
        raise ValueError('regular extent does not match replacement')
    read = b'/usr/bin/sha256sum /persist/run/session/latest\nexit 7\n'
    tools = arch_userspace._files(('/usr/bin/stat', '/usr/bin/sha256sum'))
    cold = _archive(work, _REASSIGNED_STAT + read, previous, update, digest, **tools)
    rows = _REASSIGNED_ROWS + digest + b'  /persist/run/session/latest\n'
    _unchanged(work, loader, flat, cold, after, 7, rows)
    cow_tree.verify_reassigned(work, after, update)
    print('Guest owner changes, full regular run, cold Form and Linux:',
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
    first, payload = save(work, loader, flat)
    replace(work, loader, flat, first, payload)
    exchange(work, loader, flat, first, payload)
    for cut in ('cow-secondary', 'cow-primary', 'cow-flush'):
        interrupted(work, loader, flat, first, payload, cut)
    reject(work, loader, flat, first)
    extents(work, loader, flat, *tree(work, loader, flat))
    owned_tree(work, loader, flat)
    live_sync(work, loader, flat)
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
