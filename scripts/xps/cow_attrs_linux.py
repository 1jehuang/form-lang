"""Fixed Linux guest creation and readback of persisted user attributes."""
from hashlib import sha256
import re

if __package__:
    from . import cow_linux
else:
    import cow_linux


# Only data inside the fixed Linux guest. File contents never become commands.
_NAMES = br'''    getfattr --absolute-names -m '^user[.]' "$f" > /tmp/names
    count=0
    while IFS= read -r name; do
        case "$name" in
            "# file: $f"|'') continue ;;
'''
_VALUES = br'''            *) exit 1 ;;
        esac
        getfattr --absolute-names --only-values -n "$name" "$f" > /tmp/value
        size=$(stat -c %s /tmp/value)
        digest=$(sha256sum /tmp/value)
        printf 'BTRFS %s %s %s %s\n' "$f" "$name" "$size" "${digest%% *}"
        count=$((count + 1))
    done < /tmp/names
    printf 'BTRFS %s count %s\n' "$f" "$count"
done
''' + cow_linux._UNMOUNT


_REPORT = br'''btrfs check --readonly /dev/vda
printf 'BTRFS CHECK OK\n'
mount -n -t btrfs -o ro,nosuid,nodev,noexec,nodiscard /dev/vda /mnt
printf 'BTRFS FILES\n'
for f in /mnt/* /mnt/.[!.]* /mnt/..?* /mnt/desk/* /mnt/desk/.[!.]* /mnt/desk/..?*; do
    test ! -L "$f"
    if test -e "$f"; then
        case "$f" in
            /mnt/desk) test -d "$f"; stat -c '%n dir %a %u %g' "$f" ;;
            /mnt/marker|/mnt/report)
                test -f "$f"
                stat -c '%n %s %a %u %g' "$f"
                sha256sum "$f" ;;
            *) exit 1 ;;
        esac
    fi
done
for f in /mnt /mnt/desk /mnt/marker /mnt/report; do
''' + _NAMES + br'''            user.empty|user.note|user.project|user.raw) ;;
''' + _VALUES

_PROBE = cow_linux._START + _REPORT

# This is PID 1 input for the Linux reference VM, never a host shell command.
# Make the directory and the inline file on a new copy of the marker volume.
# All variable bytes are data: pass the token as one hex-encoded argument,
# including its final LF, and use literal bytes for the other two attributes.
_CREATE = cow_linux._START + br'''test "$(cat /sys/class/block/vda/size)" = 262144
btrfs check --readonly /dev/vda
mount -n -t btrfs -o rw,nosuid,nodev,noexec,noatime,nodiscard,space_cache=v2 /dev/vda /mnt
test ! -L /mnt/marker
test -f /mnt/marker
test ! -L /mnt/report
test ! -e /mnt/report
umask 022
mkdir /mnt/desk
printf 'line\n' > /mnt/report
IFS= read -r value < /tmp/note
setfattr -n user.raw -v 0x0001ff0a /mnt/report
setfattr -n user.empty -v '' /mnt/report
setfattr -n user.note -v "$value" /mnt/report
setfattr -n user.project -v "$value" /mnt/desk
umount -n /mnt
printf 'BTRFS EDITED\n'
''' + _REPORT

_CAPACITY = cow_linux._START + cow_linux._INVENTORY + br'''for f in /mnt /mnt/*; do
''' + _NAMES + br'''            user.[a-g]|user.x*) ;;
''' + _VALUES


def _expected(marker, value, edited):
    if type(edited) is not bool or marker == value or any(
            type(s) is not bytes or not re.fullmatch(rb'[a-f0-9]{32}\n', s)
            for s in (marker, value)):
        raise ValueError('expected distinct marker and attribute tokens and boolean stage')
    rows = [b'/mnt/desk dir 755 0 0', *cow_linux._expected({'marker': marker, 'report': b'line\n'})]
    report = {'note': value, 'raw': b'\x00\x01\xff\n'}
    if not edited:
        report['empty'] = b''
    for path, attrs in [('/mnt', {}), ('/mnt/desk', {'project': value}),
                        ('/mnt/marker', {}), ('/mnt/report', report)]:
        for name, raw in sorted(attrs.items()):
            rows.append(f'BTRFS {path} user.{name} {len(raw)} {sha256(raw).hexdigest()}'.encode())
        rows.append(f'BTRFS {path} count {len(attrs)}'.encode())
    return rows


def create(work, marker, value):
    """Ask Linux to originate the metadata, then check every row read-only."""
    rows = _expected(marker, value, False)
    tools = ('/usr/bin/cat', '/usr/bin/mkdir', '/usr/bin/setfattr', '/usr/bin/getfattr')
    files = cow_linux._control_files(_CREATE, tools)
    files['/tmp/note'] = b'0x' + value.hex().encode('ascii') + b'\n'
    archive = cow_linux.linux_control.newc(files)
    if marker in archive:
        raise ValueError('Linux writer archive contains the disk marker')
    disk = cow_linux.initial(work, marker)
    return cow_linux._check_image(work, disk, archive, rows, exchange=True)


def verify(work, data, marker, value, *, edited):
    expected = _expected(marker, value, edited)
    archive = cow_linux._control(_PROBE, ('/usr/bin/getfattr',))
    if marker in archive or value in archive:
        raise ValueError('reference archive contains a challenge')
    cow_linux._check_image(work, data, archive, expected)


def capacity(work, data, files, value):
    rows = cow_linux._expected(files)
    if ('marker' not in files or type(value) is not bytes or
            (len(files), len(value)) not in ((1, 4096), (32, 33))):
        raise ValueError('unexpected catalog or attribute size')
    rows.append(b'BTRFS /mnt count 0')
    for file in sorted(files):
        values = {}
        if file == 'marker':
            values = {chr(97 + i): bytes([i]) for i in range(7)}
            values['x' * 250] = value
        for name, raw in sorted(values.items()):
            rows.append(f'BTRFS /mnt/{file} user.{name} {len(raw)} {sha256(raw).hexdigest()}'.encode())
        rows.append(f'BTRFS /mnt/{file} count {len(values)}'.encode())
    archive = cow_linux._control(_CAPACITY, ('/usr/bin/getfattr',))
    if files['marker'] in archive or value in archive:
        raise ValueError('reference archive contains a challenge')
    cow_linux._check_image(work, data, archive, rows)
