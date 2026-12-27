"""Cold writable-root evidence on a generated second namespace, never a host disk.

Unittest runs only option and receipt controls. The explicit module entry point
builds a verified image and exercises it on the networkless TCG fixture.
"""
import os
from pathlib import Path
import secrets
import tempfile
import unittest
from uuid import UUID

if __package__:
    from . import boot_volume, compare, cow_linux, cow_media, guest_build, linux_control, persist_format
    from . import test_persist_media as vm
else:
    import boot_volume, compare, cow_linux, cow_media, guest_build, linux_control, persist_format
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
