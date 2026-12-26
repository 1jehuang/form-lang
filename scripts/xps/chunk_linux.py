"""Disposable Linux population of a fresh comparison tree, never caller media."""
from dataclasses import replace
import os
import re
import stat
import subprocess as sp

if __package__:
    from . import arch_userspace, linux_control, root_media, sparse_root
else:
    import arch_userspace
    import linux_control
    import root_media
    import sparse_root

_INIT = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
mount -n -t proc proc /proc
mount -n -t sysfs sysfs /sys
mount -n -t devtmpfs devtmpfs /dev
test -b /dev/vda
mount -n -t btrfs -o nodiscard,subvol=@log /dev/vda /mnt
test -f /mnt/not-log
test ! -e /mnt/wide
test ! -L /mnt/wide
fallocate -l 2368G /mnt/wide
receipt=$(stat -c 'WIDE %s %b' /mnt/wide)
umount -n /mnt
printf '%s\nFORM CONTROL DONE\n' "$receipt"
while :; do sleep 60; done
'''


def _receipt(output):
    if (output.count(b'WIDE') != 1 or output.count(b'FORM CONTROL') != 1
            or re.search(rb'(?m)^\+', output)
            or not re.search(rb'(?m)^WIDE 2542620639232 4966055936\r?\nFORM CONTROL DONE\r?\n\Z', output)):
        raise ValueError('invalid allocation receipt')


def _populate(work):
    cmd = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults', '-machine', 'q35',
           '-accel', 'tcg,thread=single', '-cpu', 'max', '-smp', '1', '-m', '512M',
           '-nic', 'none', '-display', 'none', '-monitor', 'none', '-serial', 'stdio',
           '-no-reboot', '-kernel', linux_control._KERNEL, '-initrd', 'init',
           '-append', 'console=ttyS0 noapic panic=1 loglevel=6', '-drive',
           'file=root.btrfs,if=none,id=aux,format=raw,cache=writethrough,bps_wr=4194304',
           '-device', 'virtio-blk-pci,drive=aux']
    with sp.Popen(cmd, cwd=work, env={'LC_ALL': 'C', 'TMPDIR': str(work)},
                  stdin=sp.DEVNULL, stdout=sp.PIPE) as proc:
        try:
            return linux_control._serial(proc.stdout, 80)
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=4)
            except sp.TimeoutExpired:
                proc.kill()
                proc.wait()
                raise


def _private(path):
    if not path.is_absolute():
        raise ValueError('expected absolute directory')
    info = root_media.volume._directory(path).lstat()
    if info.st_uid != os.geteuid() or info.st_mode & 0o077:
        raise ValueError('expected private directory')
    return info


def _check(image, length, limit):
    info = image.lstat()
    if (not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or info.st_uid != os.geteuid()
            or info.st_size != length or info.st_blocks * 512 > limit << 20):
        raise ValueError('invalid sparse allocation fixture')
    return info


def allocate(parent, files):
    """Caller exclusively owns parent throughout. Never reuse even a failed population."""
    _private(parent)
    work = parent / 'population'
    work.mkdir(mode=0o700)
    directory = _private(work)
    tree = root_media.prepare_system(work, files)
    image = work / 'root.btrfs'
    length = root_media.system_bytes()
    if tree.partition != image or tree.length != length:
        raise ValueError('unexpected comparison tree')
    inputs = arch_userspace.allocation_files()
    inputs.update({'/lib': linux_control.Link('usr/lib'), '/proc': None, '/sys': None,
                   '/mnt': None, '/tmp': None, '/run': None, '/init': _INIT})
    with (work / 'init').open('xb') as out:
        out.write(linux_control.newc(inputs))
    before = _check(image, length, 96)
    # Pin the inode across population so unlink/recreate cannot recycle it.
    with image.open('rb') as src:
        def validate(limit):
            if (not os.path.samestat(directory, _private(work))
                    or not os.path.samestat(before, os.fstat(src.fileno()))
                    or not os.path.samestat(before, _check(image, length, limit))):
                raise ValueError('allocation fixture replaced')

        validate(96)
        _receipt(_populate(work))
        validate(512)
        digest = sparse_root.stream(src, length)
        validate(512)
    return replace(tree, digest=digest)
