"""Punch holes in a NEW test filesystem inside Linux, never in caller media."""
from dataclasses import replace
from hashlib import file_digest, sha256
import os
import re
import secrets

if __package__:
    from . import arch_userspace, chunk_linux, linux_control, root_media
else:
    import arch_userspace
    import chunk_linux
    import linux_control
    import root_media

# Offset, end (exclusive), allocated 512-byte blocks. 'keep' is unwritten
# but allocated, not a missing extent. All files start as nonzero Zstd data.
_SHAPE = {
    '/s-all': (0, 32768, 0),
    '/s-end': (16384, 32768, 32),
    '/s-head': (0, 8192, 48),
    '/s-keep': (4096, 12288, 64),
    '/s-mid': (8192, 16384, 48),
}
# Reserve checksum rows for our paths even with a log prefix or filename suffix.
_FILE_ROW = re.compile(rb'[0-9a-fA-F]{64}[ \t]+\*?(?:' + b'|'.join(
    re.escape(name.encode()) for name in _SHAPE) + rb')')
_DONE = b'FORM CONTROL DONE\n'
_POPULATE = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
mount -n -t proc proc /proc
mount -n -t sysfs sysfs /sys
mount -n -t devtmpfs devtmpfs /dev
test -b /dev/vda
mount -n -t btrfs -o noatime,nodiscard,subvol=@ /dev/vda /mnt
for a in head mid end all keep; do test -f /mnt/s-$a; test ! -L /mnt/s-$a; test "$(stat -c %s /mnt/s-$a)" = 32768; done
fallocate -p -o 0 -l 8192 /mnt/s-head
fallocate -p -o 8192 -l 8192 /mnt/s-mid
fallocate -p -o 16384 -l 16384 /mnt/s-end
fallocate -p -o 0 -l 32768 /mnt/s-all
fallocate -p -o 4096 -l 8192 /mnt/s-keep
fallocate -o 4096 -l 8192 /mnt/s-keep
stat -c 'GAP %n %s %b' /mnt/s-all /mnt/s-end /mnt/s-head /mnt/s-keep /mnt/s-mid
umount -n /mnt
printf 'FORM CONTROL DONE\n'
while :; do sleep 60; done
'''
_READ = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
# Finish I/O before emitting the strict receipt. Linux can report clock
# calibration during a cold checksum read, but the frame admits no gaps.
rows=$(sha256sum /s-all /s-end /s-head /s-keep /s-mid)
printf 'FORM SPARSE\n%s\nFORM CONTROL DONE\n' "$rows"
while :; do sleep 60; done
'''


def _trace(output, marker, tail):
    rows = output.replace(b'\r\n', b'\n')
    if (rows.count(marker) != 1 or rows.count(b'FORM CONTROL') != 1
            or not rows.endswith(tail + _DONE)
            or rows[:-len(tail + _DONE)] and rows[-len(tail + _DONE)-1] != 10):
        raise ValueError('missing, stale or repeated sparse receipt')
    return rows[:-len(tail + _DONE)]


def _populated(output):
    results = b''.join(f'GAP /mnt{name} 32768 {n}\n'.encode()
                       for name, (_, _, n) in _SHAPE.items())
    _trace(output, b'GAP /mnt/s-all', results)
    if output.count(b'GAP ') != len(_SHAPE):
        raise ValueError('extra allocation receipt')


def _files(seed):
    files = {}
    for name in _SHAPE:
        pattern = sha256(seed + name.encode()).hexdigest().encode()
        files[name] = pattern * 512
    return files


def _logical(files):
    result = dict(files)
    for name, (start, end, _) in _SHAPE.items():
        data = files[name]
        if len(data) != 32768 or b'\0' in data:
            raise ValueError('expected a filled source file')
        result[name] = data[:start] + bytes(end-start) + data[end:]
    return result


def receipt(output, files):
    expected = b'FORM SPARSE\n' + b''.join(
        f'{sha256(files[name]).hexdigest()}  {name}\n'.encode() for name in _SHAPE)
    prefix = _trace(output, b'FORM SPARSE', expected)
    if _FILE_ROW.search(prefix):
        raise ValueError('extra sparse file receipt')


def create(parent):
    """Exclusive, newly created compact fixture; do not accept an input disk."""
    chunk_linux._private(parent)
    work = parent / 'punch'
    work.mkdir(mode=0o700)
    directory = chunk_linux._private(work)
    files = arch_userspace.sparse_files()
    files.update({'/sbin/init': _READ, '/lib': linux_control.Link('usr/lib'),
                  '/dev': None, '/proc': None, '/sys': None, '/run': None, '/tmp': None})
    files.update(_files(secrets.token_bytes(32)))
    logical = _logical(files)
    tree = root_media.prepare(work, files)
    image = work / 'root.btrfs'
    if tree.partition != image or tree.length != 256 << 20:
        raise ValueError('unexpected compact comparison root')
    tools = arch_userspace.allocation_files()
    tools.update({'/lib': linux_control.Link('usr/lib'), '/proc': None, '/sys': None,
                  '/mnt': None, '/tmp': None, '/run': None, '/init': _POPULATE})
    with (work / 'init').open('xb') as output:
        output.write(linux_control.newc(tools))
    before = chunk_linux._check(image, tree.length, 96)
    with image.open('rb') as src:
        def stable():
            if (not os.path.samestat(directory, chunk_linux._private(work))
                    or not os.path.samestat(before, os.fstat(src.fileno()))
                    or not os.path.samestat(before, chunk_linux._check(image, tree.length, 128))):
                raise ValueError('replaced compact test root')
        stable()
        _populated(chunk_linux._populate(work))
        stable()
        digest = file_digest(src, 'sha256').hexdigest()
        stable()
    if digest == tree.digest:
        raise ValueError('image not updated')
    return replace(tree, digest=digest, archive=root_media.expected(logical)), logical
