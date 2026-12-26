"""Linux-only early driver archive for the *generated* NVMe comparison disk.

No caller paths or shell commands. The bytes below are /init in a TCG guest;
this module never runs mount, insmod, blkid or switch_root on the host.
"""
import re

if __package__:
    from . import arch_userspace, boot_volume, linux_nvme_files
else:
    import arch_userspace, boot_volume, linux_nvme_files

_TOOLS = ('/bin/sh', '/usr/bin/insmod', '/usr/bin/blkid', '/usr/bin/mount',
          '/usr/bin/sleep', '/usr/bin/switch_root')
_PREFIX = 'initrd=\\initramfs-linux.img '


def cmdline(fsid):
    if fsid is None:
        raise ValueError('Linux NVMe reference requires a filesystem UUID')
    # root_options admits only a canonical nonzero UUID and fixed ro flags.
    return _PREFIX + boot_volume.root_options(fsid)


def files(fsid):
    options = cmdline(fsid).encode('ascii')
    drivers = linux_nvme_files.files()
    if tuple(drivers) != linux_nvme_files.ORDER:
        raise ValueError('unexpected Linux driver closure')
    inputs = arch_userspace._files(_TOOLS)
    inputs.update(drivers)
    inputs.update(dict.fromkeys(('/proc', '/sys', '/sysroot', '/run')))
    # Never take a root from an untrusted command line. Require the fixed
    # selector and separately verify the partition and probed filesystem.
    inputs['/init'] = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
mount -n -t proc proc /proc
mount -n -t sysfs sysfs /sys
mount -n -t devtmpfs devtmpfs /dev
IFS= read -r options < /proc/cmdline
test "$options" = 'INSERT_CMD'
'''.replace(b'INSERT_CMD', options) + b''.join(
        b'insmod ' + path.encode('ascii') + b'\n' for path in linux_nvme_files.ORDER
    ) + br'''node=/dev/nvme0n1p2
for i in 1 2 3 4 5; do
    test -b "$node" && break
    sleep 1
done
test -b "$node"
IFS= read -r start < /sys/class/block/nvme0n1p2/start
IFS= read -r sectors < /sys/class/block/nvme0n1p2/size
test "$start:$sectors" = 2099200:7999474319
test "$(blkid -p -s TYPE -o value "$node")" = btrfs
fsid=$(blkid -p -s UUID -o value "$node")
test "$fsid" = 'INSERT_UUID'
mount -n -t btrfs -o ro,nodiscard,subvol=@ "$node" /sysroot
seen=0
while read -r dev path kind flags tail; do
    test "$path" = /sysroot || continue
    test "$dev:$kind:$seen" = "$node:btrfs:0"
    case ",$flags," in *,ro,*) ;; *) exit 1 ;; esac
    case ",$flags," in *,subvol=/@,*) ;; *) exit 1 ;; esac
    seen=1
done < /proc/mounts
test "$seen" = 1
test -x /sysroot/sbin/init
test -f /sysroot/etc/form-root
printf 'FORM NVME %s %s %s %s ro @\n' "$node" "$start" "$sectors" "$fsid"
exec switch_root /sysroot /sbin/init
'''.replace(b'INSERT_UUID', fsid.encode('ascii'))
    return inputs


def evidence(output, fsid):
    """Require the actual controller, early archive and probed read-only mount."""
    options = cmdline(fsid).encode('ascii')
    fp = fsid.encode('ascii')
    marker = b'FORM NVME /dev/nvme0n1p2 2099200 7999474319 ' + fp + b' ro @'
    # Match whole timestamped kernel payloads in order. In particular, an
    # early driver mentioning a volume is not proof of its first mount.
    kernel = rb'^\[ *[0-9]+\.[0-9]{6}\] '
    def logged(payload):
        return kernel + re.escape(payload) + rb'\r?$'

    patterns = (rb'^BdsDxe: starting Boot[0-9A-F]{4} [^\r\n]{0,256}/Pci\(0x5,0x0\)/NVMe\(0x1,',
                logged(b'Kernel command line: ' + options),
                kernel + rb'Freeing initrd memory: [1-9][0-9]*K\r?$',
                logged(b'Run /init as init process'),
                logged(b'nvme nvme0: pci function 0000:00:05.0'),
                logged(b' nvme0n1: p1 p2'),
                logged(b'BTRFS info (device nvme0n1p2): first mount of filesystem ' + fp),
                logged(b'BTRFS info (device nvme0n1p2): using crc32c checksum algorithm'),
                rb'^' + re.escape(marker) + rb'\r?$', b'running in system mode')
    if not isinstance(output, bytes) or output.count(b'FORM NVME') != 1:
        raise RuntimeError('missing or ambiguous Linux NVMe mount')
    pos = 0
    for pattern in patterns:
        match = re.compile(pattern, re.MULTILINE).search(output, pos)
        if match is None:
            raise RuntimeError('missing or reordered Linux NVMe evidence')
        pos = match.end()
