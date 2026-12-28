"""Make a bounded Linux Btrfs fixture, then check it in an isolated Linux VM.

There is no input device, mountpoint, disk pathname, or host mount operation.
The initial regular file is created exclusively inside a private directory.
The verifier gets another copy on a snapshot drive, never the expected data.
Only fixed guest edit tests give Linux write access to a disposable copy.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile

if __package__:
    from . import arch_userspace, cow_media, cow_sectors, cow_subvolume, linux_control
else:
    import arch_userspace, cow_media, cow_sectors, cow_subvolume, linux_control


def initial(work, token, *, collision=None):
    """Only fixed regular-file names in our fresh mkfs root, never user paths."""
    data = _initial(work, token, collision=collision)
    cow_media.inspect(data)
    return data


def _initial(work, token, *, collision=None, at=False):
    """Each fixture checks its own root graph before publishing these bytes."""
    if collision is not None and (type(collision) is not str or collision not in ('tmp', 'init')):
        raise ValueError('unknown reserved-name fixture')
    if type(token) is not bytes or not re.fullmatch(rb'[a-f0-9]{32}\n', token):
        raise ValueError('expected a fresh marker')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp).resolve()
        root = d / 'root'
        root.mkdir()
        root.chmod(0o755)
        if at:
            root = root / '@'
            root.mkdir()
            root.chmod(0o755)
        name = 'marker' if collision is None else collision
        with (root / name).open('xb') as f:
            f.write(token)
            os.fchmod(f.fileno(), 0o644)
        target = d / 'test.btrfs'
        with target.open('xb') as f:
            f.truncate(cow_media.SIZE)
            stat = os.fstat(f.fileno())
        if not target.is_file() or stat.st_nlink != 1 or stat.st_blocks:
            raise ValueError('expected an empty sparse file')
        cmd = ['/usr/bin/unshare', '--user', '--map-root-user', '--',
               '/usr/bin/mkfs.btrfs', '-q', '-K', '-s', '4096', '-n', '16384',
               '-m', 'dup', '-d', 'single', '--csum', 'crc32c', '--rootdir', 'root',
               *(('--subvol', '@') if at else ()), 'test.btrfs']
        subprocess.run(cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d), 'PATH': '/usr/bin'},
                       stdin=subprocess.DEVNULL, capture_output=True, timeout=60, check=True)
        if target.is_symlink() or not target.is_file() or not os.path.samestat(target.stat(), stat):
            raise ValueError('fixture replaced')
        with target.open('rb') as f:
            if any(f.read(cow_media.PAGE)):
                raise ValueError('non-empty reserved page')
            return cow_media.ANCHOR + f.read(cow_media.SIZE - cow_media.PAGE + 1)


# This script exists only in the Linux reference guest's initramfs. File
# names are never substituted into shell code. Check all files, even hidden
# ones, and require unmount to succeed before accepting the transcript.
_START = br'''#!/bin/sh
set -eu
export PATH=/usr/bin LC_ALL=C
mount -n -t proc proc /proc
mount -n -t sysfs sysfs /sys
mount -n -t devtmpfs devtmpfs /dev
test -b /dev/vda
'''
_EDIT = br'''test "$(cat /sys/class/block/vda/size)" = 262144
btrfs check --readonly /dev/vda
mount -n -t btrfs -o rw,nosuid,nodev,noexec,noatime,nodiscard,space_cache=v2 /dev/vda /mnt
for f in /mnt/empty /mnt/marker /mnt/second; do
    test ! -L "$f"
    test -f "$f"
done
test ! -s /mnt/empty
test ! -e /mnt/reply
test ! -L /mnt/reply
sha256sum /mnt/second > /mnt/reply
rm /mnt/empty
printf 'changed by linux\n' > /mnt/marker
umount -n /mnt
printf 'BTRFS EDITED\n'
'''
_INVENTORY = br'''btrfs check --readonly /dev/vda
printf 'BTRFS CHECK OK\n'
mount -n -t btrfs -o ro,nosuid,nodev,noexec,nodiscard /dev/vda /mnt
'''
_FILES = br'''printf 'BTRFS FILES\n'
for f in /mnt/* /mnt/.[!.]* /mnt/..?*; do
    test ! -L "$f"
    if test -e "$f"; then
        test -f "$f"
        stat -c '%n %s %a %u %g' "$f"
        sha256sum "$f"
    fi
done
'''
_INVENTORY += _FILES
_UNMOUNT = br'''printf 'BTRFS END\n'
umount -n /mnt
printf 'FORM CONTROL DONE\n'
while :; do sleep 30; done
'''
_READBACK = _INVENTORY + _UNMOUNT


def _archive(*, exchange=False):
    extra = ('/usr/bin/cat', '/usr/bin/rm') if exchange else ()
    probe = _START + (_EDIT if exchange else b'') + _READBACK
    return _control(probe, extra)


def _control(probe, extra):
    return linux_control.newc(_control_files(probe, extra))


def _control_files(probe, extra):
    files = arch_userspace._files(('/bin/sh', '/usr/bin/btrfs', '/usr/bin/sleep', '/usr/bin/mount',
                                    '/usr/bin/umount', '/usr/bin/stat', '/usr/bin/sha256sum', *extra))
    files.update({'/lib': linux_control.Link('usr/lib'), '/proc': None, '/sys': None,
                  '/mnt': None, '/tmp': None, '/run': None, '/init': probe})
    return files


# Run the same ordinary libc client used in Form, not a shell imitation
# of linkat. It only sees a fresh writable copy in this networkless guest.
_TMPFILE = br'''test "$(cat /sys/class/block/vda/size)" = 262144
btrfs check --readonly /dev/vda
mount -n -t btrfs -o rw,nosuid,nodev,noexec,noatime,nodiscard,space_cache=v2 /dev/vda /persist
umask 022
reply=$(/bin/save-report)
test "$reply" = 'FORM TMPFILE OK'
umount -n /persist
printf 'BTRFS EDITED\n'
'''


def _temporary(work, data, client, marker, token):
    """A fixed guest workload; no host paths, arbitrary devices or mounts."""
    if any(type(s) is not bytes or not re.fullmatch(rb'[a-f0-9]{32}\n', s) for s in (marker, token)):
        raise ValueError('invalid temporary file marker or report')
    if marker not in data or token in data or marker == token:
        raise ValueError('unexpected temporary file initial data')
    expected = _expected({'marker': marker, 'report': token})
    files = _control_files(_START + _TMPFILE + _READBACK, ('/usr/bin/cat',))
    files.update({'/persist': None, '/bin/save-report': client, '/token': token})
    archive = linux_control.newc(files)
    if marker in archive:
        raise ValueError('reference archive supplies the marker')
    _check_image(work, data, archive, expected, exchange=True)


def _expected(files):
    if not 1 <= len(files) <= 32:
        raise ValueError('expected 1..32 test files')
    rows = []
    for name, content in sorted(files.items()):
        if (not re.fullmatch(r'[a-z][a-z0-9]{0,63}', name) or type(content) is not bytes
                or len(content) > 2048):
            raise ValueError('not a test file')
        rows.extend((f'/mnt/{name} {len(content)} 644 0 0',
                     f'{sha256(content).hexdigest()}  /mnt/{name}'))
    return [row.encode('ascii') for row in rows]


def _receipt(out, expected, *, exchange=False, data_bytes=0, prior_bytes=None):
    out = out.replace(b'\r\n', b'\n')
    if b'\r' in out:
        raise ValueError('bad Linux serial line')
    lines = out.removesuffix(b'\n').split(b'\n')
    banner = rb'(?:\[ *[0-9]+\.[0-9]+\] )?Linux version ' + re.escape(os.uname().release.encode()) + rb' .+'
    versions = [line for line in lines if b'Linux version' in line]
    if len(versions) != 1 or not re.fullmatch(banner, versions[0]):
        raise ValueError('incomplete Linux Btrfs witness')

    def space(amount, section, *, final=False):
        if type(amount) is not int or not 0 <= amount <= cow_sectors.LIMIT or amount % 4096:
            raise ValueError('invalid Btrfs data budget')
        summary = f'found {163840 + amount} bytes used, no error found'.encode('ascii')
        if amount:
            # Bind the counters to this check, before either edit or mount.
            allocation = [line.strip() for line in section if any(k in line for k in (
                b'error found', b'total csum bytes:', b'total tree bytes:',
                b'file data blocks allocated:', b'referenced ', b'BTRFS CHECK OK'))]
            required = [summary, f'total csum bytes: {amount // 1024}'.encode('ascii'),
                        b'total tree bytes: 163840',
                        f'file data blocks allocated: {amount}'.encode('ascii'),
                        f'referenced {amount}'.encode('ascii')]
            if final:
                required.append(b'BTRFS CHECK OK')
            if allocation != required:
                raise ValueError('unexpected Linux allocation summary')
        return summary

    wanted = [versions[0]]
    section = lines
    if exchange:
        if (prior_bytes is None) != (data_bytes == 0) or prior_bytes == 0:
            raise ValueError('missing paired Btrfs budgets')
        if lines.count(b'BTRFS EDITED') != 1:
            raise ValueError('missing Linux edit boundary')
        split = lines.index(b'BTRFS EDITED')
        wanted.extend((space(0 if prior_bytes is None else prior_bytes, lines[:split]),
                       b'BTRFS EDITED'))
        section = lines[split + 1:]
    elif prior_bytes is not None:
        raise ValueError('unexpected prior Btrfs budget')
    summary = space(data_bytes, section, final=True)
    wanted.extend((summary, b'BTRFS CHECK OK', b'BTRFS FILES', *expected,
                   b'BTRFS END', linux_control._DONE))
    # Ignore unrelated boot messages, never additional or misplaced evidence.
    evidence = [line for line in lines if any(s in line for s in (
        b'Linux version', b'error found', b'BTRFS ', b'/mnt/', b'FORM SQL', linux_control._DONE))]
    if evidence != wanted or lines[-1] != linux_control._DONE:
        raise ValueError('Linux check, file, or unmount mismatch')
    if lines[lines.index(b'BTRFS FILES') + 1:lines.index(b'BTRFS END')] != expected:
        raise ValueError('unexpected Linux file row')


def _same_disk(path, saved):
    current = path.lstat()
    if (not stat.S_ISREG(current.st_mode) or current.st_nlink != 1
            or current.st_size != cow_media.SIZE or not os.path.samestat(current, saved)):
        raise ValueError('test disk replaced or resized')


def _observe(work, data, files, *, exchange=False):
    expected = _expected(files)
    archive = _archive(exchange=exchange)
    if exchange and (files['second'] in archive or files['reply'] in archive):
        raise ValueError('Linux archive contains the challenge')
    return _check_image(work, data, archive, expected, exchange=exchange)


def _check_image(work, data, archive, expected, *, exchange=False, data_bytes=0, prior_bytes=None,
                 subvolume=False):
    """Both fixed controls see only a fresh, private copy of a designated image."""
    if subvolume and (exchange or data_bytes or prior_bytes is not None):
        raise ValueError('read-only inline subvolume fixture only')
    state = cow_subvolume.inspect(data) if subvolume else cow_media.inspect(data)
    kernel = linux_control._KERNEL
    if not kernel.is_file() or kernel.is_symlink() or not 0 < kernel.stat().st_size <= linux_control._LIMIT:
        raise ValueError('expected the installed Linux image')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp).resolve()
        linux_control._plain(archive)
        with (d / 'initrd').open('xb') as f:
            f.write(archive)
        disk = d / 'verify.raw'
        with disk.open('xb') as f:
            f.write(data)
            saved = os.fstat(f.fileno())
        _same_disk(disk, saved)
        drive = 'file=verify.raw,if=none,id=aux,format=raw,'
        drive += ('cache=writethrough,discard=ignore,bps_wr=4194304' if exchange
                  else 'readonly=on,snapshot=on')
        cmd = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults',
               '-machine', 'q35', '-accel', 'tcg,thread=single', '-cpu', 'max', '-smp', '1',
               '-m', '512M', '-nic', 'none', '-display', 'none', '-monitor', 'none',
               '-serial', 'stdio', '-no-reboot', '-kernel', kernel, '-initrd', 'initrd',
               '-append', 'console=ttyS0 noapic panic=1 loglevel=6',
               '-drive', drive,
               '-device', 'virtio-blk-pci,drive=aux']
        with subprocess.Popen(cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d)},
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE) as proc:
            try:
                out = linux_control._serial(proc.stdout)
            finally:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
                    raise
        if subvolume:
            cow_subvolume._receipt(out, expected, os.uname().release.encode())
        else:
            _receipt(out, expected, exchange=exchange, data_bytes=data_bytes, prior_bytes=prior_bytes)
        _same_disk(disk, saved)
        with disk.open('rb') as f:
            after = f.read(cow_media.SIZE + 1)
        if not exchange and after != data:
            raise ValueError('Linux verification changed disk bytes')
        if exchange:
            latest = cow_media.inspect(after)
            if latest.fsid != state.fsid or latest.generation <= state.generation:
                raise ValueError('Linux did not advance the test filesystem')
            state = latest
    print('Linux checked and mounted generation', state.generation, len(expected), 'rows',
          sha256(after).hexdigest(), flush=True)
    return after


def verify(work, data, files):
    """Read the exact Form-written image using only the installed Linux kernel."""
    _observe(work, data, files)


def edit(work, data, payload):
    """Let Linux edit a fresh copy and compute a reply using only the disk."""
    if type(payload) is not bytes or len(payload) != 2048:
        raise ValueError('expected a 2048-byte challenge')
    reply = sha256(payload).hexdigest().encode('ascii') + b'  /mnt/second\n'
    if type(data) is not bytes or len(data) != cow_media.SIZE:
        raise ValueError('expected a designated Btrfs test namespace')
    if reply in data:
        raise ValueError('test image already contains the reply')
    files = {'marker': b'changed by linux\n', 'second': payload, 'reply': reply}
    return _observe(work, data, files, exchange=True), reply
