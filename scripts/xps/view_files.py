"""Read only synthetic @, @home and @log views. Nothing here mounts on the host."""
from hashlib import sha256
import secrets

if __package__:
    from . import arch_userspace, linux_control, root_media
else:
    import arch_userspace
    import linux_control
    import root_media


TARGETS = ('/home', '/var/log')
_NAMES = ('/branch/value', '/home/branch/value', '/var/log/branch/value')
_INIT = br'''#!/bin/sh
set -eu
test "$$" -eq 1
export PATH=/usr/bin
# The direct Linux control (virtio, no initrd) performs two real mounts.
# Form has no vda2: its verified EFI reader projects the trees instead.
prefix=''
if test -b /dev/vda2; then
    mount -n -i -t proc proc /proc
    mount -n -i -t sysfs sysfs /sys
    mount -n -i -t btrfs -o ro,subvol=/@home /dev/vda2 /home
    mount -n -i -t btrfs -o ro,subvol=/@log /dev/vda2 /var/log
    seen=0
    while read -r id parent device root point opts rest; do
        case "$root:$point:$opts" in
            /@:/:ro,*) seen=$((seen | 1)) ;;
            /@home:/home:ro,*) seen=$((seen | 2)) ;;
            /@log:/var/log:ro,*) seen=$((seen | 4)) ;;
        esac
    done < /proc/self/mountinfo
    test "$seen" -eq 7
    prefix='\nVIEW LINUX RO 7\n'
fi
test -d /home
test -d /var/log
test -s /homebrew
test -s /var/logs
test ! -e /@home
test ! -e /@log
test ! -e /not-selected
set -- /branch/value
if test -e /home/branch/value; then
    test -d /home/empty
    test ! /branch/value -ef /home/branch/value
    set -- "$@" /home/branch/value
fi
if test -e /var/log/branch/value; then
    test -d /var/log/empty
    test ! /branch/value -ef /var/log/branch/value
    test ! /home/branch/value -ef /var/log/branch/value
    set -- "$@" /var/log/branch/value
fi
rows=$(sha256sum "$@")
# Emit the entire receipt together, after hashing. Kernel messages during
# sha256sum must not split the mount evidence from the three file rows.
printf '%bFORM VIEWS\n%s\nFORM CONTROL DONE\n' "$prefix" "$rows"
while :; do sleep 60; done
'''


def create(work):
    # Same relative name, independently generated contents, no host traversal.
    values = tuple(secrets.token_hex(32).encode() * n for n in (1, 1025, 2049))
    files = arch_userspace._files(('/bin/sh', '/usr/bin/mount', '/usr/bin/sha256sum', '/usr/bin/sleep'))
    files.update({'/sbin/init': _INIT, '/lib': linux_control.Link('usr/lib'),
                  '/dev': None, '/proc': None, '/sys': None, '/run': None, '/tmp': None,
                  '/home': None, '/var/log': None, '/homebrew': b'h', '/var/logs': b'l',
                  '/branch/value': values[0]})
    home, log = ({'/branch/value': linux_control.Mode(data, 0o640), '/empty': None}
                 for data in values[1:])
    tree = root_media.prepare_views(work, files, home, log)
    return tree, (files, home, log), values


def extra(fsid, point):
    name = dict(zip(TARGETS, ('@home', '@log'), strict=True))[point]
    return f'systemd.mount-extra=UUID={fsid}:{point}:btrfs:ro,subvol=/{name}'


def receipt(output, values, targets, *, linux=False):
    if (type(output) is not bytes or type(values) is not tuple or len(values) != 3
            or any(type(v) is not bytes or not v for v in values) or len(set(values)) != 3
            or type(linux) is not bool or type(targets) is not tuple
            or any(type(p) is not str or p not in TARGETS for p in targets)
            or len(set(targets)) != len(targets) or linux and set(targets) != set(TARGETS)):
        raise ValueError('invalid view challenge')
    body = b'FORM VIEWS\n'
    for path, value, point in zip(_NAMES, values, (None, *TARGETS), strict=True):
        if point is None or point in targets:
            body += sha256(value).hexdigest().encode() + b'  ' + path.encode() + b'\n'
    body += b'FORM CONTROL DONE\n'
    if linux:
        body = b'VIEW LINUX RO 7\n' + body
        output = output.replace(b'\r\n', b'\n')
        if (output.count(b'VIEW LINUX') != 1 or output.count(b'FORM VIEW') != 1
                or output.count(b'FORM CONTROL') != 1 or not output.endswith(body)
                or len(output) > len(body) and output[-len(body)-1:-len(body)] != b'\n'):
            raise ValueError('unexpected Linux views')
    elif output != body:
        raise ValueError('unexpected Form views')
