"""Exercise selected data on both sides of a large, unselected checksum range."""
from dataclasses import replace
from hashlib import sha256
import os
import re
import secrets

if __package__:
    from . import arch_userspace, chunk_linux, linux_control, root_media, sparse_root
else:
    import arch_userspace
    import chunk_linux
    import linux_control
    import root_media
    import sparse_root


# Two bounded writes inside separate Linux VMs. Only the second carries
# /challenge. Neither the sibling payloads nor /challenge enter the ESP.
_START = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
mount -n -t proc proc /proc
mount -n -t sysfs sysfs /sys
mount -n -t devtmpfs devtmpfs /dev
test -b /dev/vda
mount -n -t btrfs -o noatime,nodiscard,nosuid,nodev,noexec,compress=no,subvol=@log /dev/vda /mnt
test -f /mnt/not-log
'''
_FILL = br'''test ! -e /mnt/fill-$id
test ! -L /mnt/fill-$id
dd if=/dev/zero of=/mnt/fill-$id bs=1M count=132 conv=fsync status=none
stat -c 'PAGES %n %s %b' /mnt/fill-$id
umount -n /mnt
'''
_OVERWRITE = br'''mount -n -t btrfs -o noatime,nodiscard,nosuid,nodev,noexec,compress=no,subvol=@ /dev/vda /mnt
test -f /mnt/late
test ! -L /mnt/late
test "$(stat -c %s /mnt/late)" = 131072
cat /challenge >/mnt/late
umount -n /mnt
'''
_END = br'''printf 'FORM CONTROL DONE\n'
while :; do sleep 60; done
'''
# Finish both slow reads before opening the strict serial frame. A delayed
# Linux clocksource message during I/O must not split the receipt. Under
# set -e a failed sha256sum terminates the shell before either marker.
_READ = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
rows=$(sha256sum /episode /late)
printf 'FORM PAGED\n%s\nFORM CONTROL DONE\n' "$rows"
while :; do sleep 60; done
'''


def _filled(output, second):
    ident = b'b' if second else b'a'
    line = b'PAGES /mnt/fill-' + ident + b' 138412032 270336'
    rows = output.replace(b'\r\n', b'\n')
    if (rows.count(b'PAGES ') != 1 or rows.count(b'FORM CONTROL') != 1
            or not re.search(rb'(?m)^' + line + rb'\n', rows)
            or not rows.endswith(b'\nFORM CONTROL DONE\n')):
        raise ValueError('missing allocation receipt')


def receipt(output, files):
    rows = output.replace(b'\r\n', b'\n')
    data = b''.join(f'{sha256(files[name]).hexdigest()}  {name}\n'.encode()
                    for name in ('/episode', '/late'))
    prefix, marker, suffix = rows.partition(b'FORM PAGED\n')
    if (not marker or prefix and not prefix.endswith(b'\n')
            or b'FORM CONTROL' in prefix or b'FORM PAGED' in prefix
            or re.search(rb'[0-9a-fA-F]{64}[ \t]+\*?/(episode|late)', prefix)
            or suffix != data + b'FORM CONTROL DONE\n'):
        raise ValueError('invalid paged checksum receipt')


def create(parent):
    """Never accept caller media. Charge at most two 80s rate-limited boots."""
    chunk_linux._private(parent)
    work = parent / 'paged'
    work.mkdir(mode=0o700)
    directory = chunk_linux._private(work)
    files = arch_userspace.sparse_files()
    files.update({'/sbin/init': _READ, '/lib': linux_control.Link('usr/lib'),
                  '/dev': None, '/proc': None, '/sys': None, '/run': None, '/tmp': None,
                  '/episode': secrets.token_bytes(18 << 20), '/late': secrets.token_bytes(131072)})
    tree = root_media.prepare_system(work, files)
    fsid = tree.fsid()
    image = work / 'root.btrfs'
    if tree.partition != image or tree.length != root_media.system_bytes():
        raise ValueError('unexpected paged test tree')
    tools = arch_userspace._files(('/bin/sh', '/usr/bin/mount', '/usr/bin/umount',
                                   '/usr/bin/dd', '/usr/bin/stat', '/usr/bin/cat', '/usr/bin/sleep'))
    tools.update({'/lib': linux_control.Link('usr/lib'), '/proc': None, '/sys': None,
                  '/mnt': None, '/tmp': None, '/run': None})
    before = chunk_linux._check(image, tree.length, 96)
    with image.open('rb') as src:
        def stable():
            if (not os.path.samestat(directory, chunk_linux._private(work))
                    or not os.path.samestat(before, os.fstat(src.fileno()))
                    or not os.path.samestat(before, chunk_linux._check(image, tree.length, 512))
                    or tree.fsid() != fsid):
                raise ValueError('replaced paged test root')

        for second in (False, True):
            if second:
                # Small rewrites can recycle a low free hole. Force a large extent
                # and independently check its actual placement before any replay.
                tools['/challenge'] = files['/late'] = secrets.token_bytes(16 << 20)
            tools['/init'] = (_START + (b'id=b\n' if second else b'id=a\n') + _FILL
                              + (_OVERWRITE if second else b'') + _END)
            init = work / 'init'
            with init.open('xb') as out:
                out.write(linux_control.newc(tools))
            stable()
            _filled(chunk_linux._populate(work), second)
            stable()
            if not second:
                init.unlink()
        digest = sparse_root.stream(src, tree.length)
        stable()
    if digest == tree.digest:
        raise ValueError('expected Linux writes')
    return replace(tree, digest=digest, archive=root_media.expected(files)), files
