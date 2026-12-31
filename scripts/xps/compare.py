#!/usr/bin/env python3
"""Compare one verified Form build with the running release of Arch in disposable TCG guests.

Exit 1 on observed incompatibility. Exit 2 on test failure or missing evidence.
Passing guest tests is not authorization to install, reboot or access a real disk.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __package__:
    from . import desktop, platform_io, workbench, firmware_boot, handoff, native_boot
    from . import arch_userspace, boot_volume, chunk_fixture, chunk_linux, console_byte, console_edit, console_line, console_nano, efi_guest, efi_kernel, guest_build, hard_init, linux_control, root_media, root_probe, scanout
else:
    import desktop, platform_io, workbench, firmware_boot, handoff, native_boot
    import arch_userspace, boot_volume, chunk_fixture, chunk_linux, console_byte, console_edit, console_line, console_nano, efi_guest, efi_kernel, guest_build, hard_init, linux_control, root_media, root_probe, scanout

# The guest comparison is not an installability verdict. These limits hold
# even if all paired workloads agree, and even if measurement fails early.
BOUNDARY = dict(physical_boot=False, drop_in=False, drop_in_blockers=[
    'external EFI media require the QEMU TCG CPUID signature; embedded Arch is RAM-only',
    'disk root imports a bounded read-only tree; root writes do not persist',
    'the supervisor lacks the physical laptop driver stack and native persistent root storage',
])

KEYS = ('pid uid opath_sys mount_proc mount_sysfs mount_tmpfs mount_cgroup2 self_status mounts '
        'block controllers unix_dgram uevent inet_stream newroot_dir').split()
MAGIC = dict(proc=0x9fa0, sysfs=0x62656572, tmpfs=0x01021994, cgroup2=0x63677270)
MOUNTS = dict(pid=1, uid=0, **{'mount_' + fs: 0 for fs in MAGIC},
              **{call + '_' + fs: magic for fs, magic in MAGIC.items() for call in ('statfs', 'fstatfs')},
              ids=1, status=1, mounts=1, procs=1, run=1, proc_create=-2)
SOCKETS = dict(pid=1, uid=0, names=1, data=1, reuse=1, path=1, netlink=1, event=1)
DEVICES = dict(pid=1, uid=0, proc=1, link=1, sys=1, dev=1, shm=1, run=1, cgroup=1, stale=1)
NOTICES = dict(pid=1, uid=0, signalfd=1, inotify=1)
ROUTES = dict(pid=1, uid=0, flags=1, strict=1, packet=1, cred=1, short=1,
              dup=1, nest=1, edge=1, close=1, rearm=1, move=1, delete=1, mount=1, frame=0, bar=0,
              empty=1, member=1, partial=1, isdir=1,
              uedrop=1, uebad=1, uecap=1, uefull=1, uedev=1,
              shared=1, cover=1, pinned=1, alias=1,
              update=1, robusy=1, rodeny=1, roflags=1, rosource=1, rwagain=1,
              hidden=1, busy=1, detach=1, reveal=1, held=1,
              ackqueue=1, ackpeek=1, ackfifo=1, ackcap=1,
              context=1, config=1, seal=1, detached=1, attach=1, ready=0, keys=0)
TTY = dict(pid=1, uid=0, open=1, legacy=1, extended=1, window=1, bounds=1, null=1)
LOCKS = dict(pid=1, uid=0, soft=8388608, hard=8388608, mmap=1, badflags=1, onfault=1,
             touch=1, locked=1, unlock=1, unaligned=1, invalidate=1, unlockall=1, munmap=1,
             exchange=1, ceiling=1, preserve=1, reclaim=1, zero=1)
RUNTIME = dict(pid=1, uid=0, proc=1, run=1, uuid=1, cmdline=1, filetypes=1, mounts=1,
               fs=1, charge=2, release=2)
GROUPS = dict(pid=1, uid=0, **dict.fromkeys((
    'mount_proc mount_sysfs mount_cgroup2 mkdir_a mkdir_b delegate ceiling empty_a enter notified '
    'proc_nested leaf_member parent_empty populated_b populated_a busy charge ancestor release '
    'leave proc_root root_member leaf_empty cleared_b cleared_a remove_b remove_a').split(), 1))
ARCH_INIT = br'''#!/bin/sh
set -eu
printf 'ARCH PID=%s\n' "$$"
read -r flag < /early_cpio
read -r part < /kernel/form/early
printf 'ARCH EARLY %s %s\n' "$flag" "$part"
[ -c /dev/console ]
printf 'ARCH CONSOLE\n' > /dev/console
/usr/bin/echo 'ARCH PIPE' | /usr/bin/cat
uid=$(/usr/bin/id -u)
release=$(/usr/bin/uname -r)
printf 'ARCH UID=%s\nARCH RELEASE=%s\n' "$uid" "$release"
/usr/lib/systemd/systemd --version
printf 'FORM CONTROL DONE\n'
/usr/bin/sleep 1
'''


def link_files(arch):
    # /init, an intermediate link and the shebang interpreter each require
    # resolution. None of the guest links is followed on the host.
    return {**arch,
        '/init': linux_control.Link('sbin/start'),
        '/sbin/start': linux_control.Link('/real-init'),
        '/bin/sh': linux_control.Link('/shell'),
        '/shell': arch['/bin/sh'],
        '/real-init': br'''#!/bin/sh
set -eu
printf 'LINK PID=%s\n' "$$"
printf 'LINK CONSOLE\n' > /dev/console
for flag in Sc Hc Sl Hl; do
    limit=$(ulimit "-$flag")
    printf 'LINK %s=%s\n' "$flag" "$limit"
done
printf 'FORM CONTROL DONE\n'
/usr/bin/sleep 1
''',
    }


def links(data):
    clean = normalize(data)
    rows = [row for row in clean.splitlines() if row.startswith(b'LINK ')]
    ends = list(linux_control._TERMINAL.finditer(clean))
    if (len(ends) != 1 or len(rows) != 6 or rows[:2] != [b'LINK PID=1', b'LINK CONSOLE'] or
            any(row.startswith(b'LINK ') for row in clean[ends[0].end():].splitlines())):
        raise ValueError('incomplete linked init')
    limits = {}
    for flag, row in zip(('Sc', 'Hc', 'Sl', 'Hl'), rows[2:]):
        value = re.fullmatch(rb'LINK ' + flag.encode() + rb'=(unlimited|0|[1-9][0-9]*)', row)
        if not value:
            raise ValueError(f'wrong resource measurement {flag}')
        limits[flag] = value[1].decode('ascii')
    return limits


def init_files(arch):
    # No host units, machine identity, secrets, network configuration or
    # filesystem table. Use a real service manager, not its version path.
    units = '/etc/systemd/system/'
    return {**arch,
        '/init': b'#!/bin/sh\nexec /usr/lib/systemd/systemd --system --unit=form-check.target --log-target=console --log-color=0\n',
        '/etc/os-release': b'ID=formtest\nNAME=FormTest\n',
        '/etc/machine-id': b'',
        '/etc/passwd': b'root:x:0:0:root:/root:/bin/sh\n',
        '/etc/group': b'root:x:0:\n',
        '/proc': None, '/sys': None, '/run': None, '/tmp': None, '/root': None, '/var': None,
        units + 'form-check.target': b'''[Unit]
Description=Form control target
DefaultDependencies=no
Wants=form-check.service
''',
        units + 'form-peer.service': b'''[Unit]
Description=Disposable lifecycle peer
DefaultDependencies=no
[Service]
Type=oneshot
RemainAfterExit=yes
TasksMax=3
LimitNOFILE=64:64
StandardOutput=null
StandardError=null
ExecStart=/bin/sh /etc/form-peer.sh start
ExecStop=/bin/sh /etc/form-peer.sh stop
''',
        '/etc/form-peer.sh': b'''#!/bin/sh
set -eu
[ "$PPID" = 1 ] && [ "$$" -gt 1 ] || exit 1
IFS= read -r cg < /proc/self/cgroup || exit 1
[ "$cg" = '0::/system.slice/form-peer.service' ] || exit 1
dir=/sys/fs/cgroup/system.slice/form-peer.service
IFS= read -r ceiling < "$dir/pids.max" || exit 1
IFS= read -r charge < "$dir/pids.current" || exit 1
[ "$ceiling" = 3 ] && [ "$charge" = 1 ] || exit 1
# Two shell children must inherit the service's own limits, not PID 1's.
soft=$(ulimit -Sn) || exit 1
hard=$(ulimit -Hn) || exit 1
[ "$soft:$hard" = 64:64 ] || exit 1
IFS= read -r max < /proc/sys/fs/file-max || exit 1
IFS= read -r cap < /proc/sys/fs/nr_open || exit 1
IFS='\t' read -r used spare total extra < /proc/sys/fs/file-nr || exit 1
[ "$max" -ge 64 ] && [ "$cap" -ge 64 ] && [ "$total" = "$max" ] || exit 1
[ "$used" -gt 0 ] && [ "$used" -le "$max" ] && [ "$spare" = 0 ] && [ -z "$extra" ] || exit 1
case "$1" in
    start) [ ! -e /run/form-started ] || exit 1; echo "$$ $charge/$ceiling $soft:$hard" > /run/form-started ;;
    stop) [ -s /run/form-started ] || exit 1; echo "$$ $charge/$ceiling $soft:$hard" > /run/form-stopped ;;
    *) exit 1 ;;
esac
''',
        '/etc/form-control.sh': b'''#!/bin/sh
set -eu
[ "$PPID" = 1 ] && [ "$$" -gt 1 ] || exit 1
[ -r /proc/1/status ] && [ -r /sys/fs/cgroup/cgroup.controllers ] || exit 1
{
    IFS= read -r cmd || exit 1
    extra=
    if IFS= read -r extra || [ -n "$extra" ]; then exit 1; fi
} < /proc/cmdline
[ -S /run/systemd/private ] || exit 1
IFS= read -r unit < /proc/self/cgroup || exit 1
[ "$unit" = '0::/system.slice/form-check.service' ] || exit 1
IFS= read -r identity < /etc/machine-id || exit 1
[ "${#identity}" = 32 ] || exit 1
case "$identity" in *[!a-f0-9]*|00000000000000000000000000000000) exit 1;; esac
reply=$(/usr/bin/systemctl --system --no-pager show --property=Id --property=ActiveState form-check.target) || exit 1
peer=form-peer.service
[ ! -e /run/form-started ] && [ ! -e /run/form-stopped ] || exit 1
/usr/bin/systemctl --system --no-pager --no-ask-password start "$peer" || exit 1
IFS=' ' read -r started first initial extra < /run/form-started || exit 1
[ "$first" = 1/3 ] && [ "$initial" = 64:64 ] && [ -z "$extra" ] || exit 1
[ "$started" -gt 1 ] && [ "$started" != "$$" ] && [ ! -e /run/form-stopped ] || exit 1
active=$(/usr/bin/systemctl --system --no-pager show --property=ActiveState --value "$peer") || exit 1
[ "$active" = active ] || exit 1
/usr/bin/systemctl --system --no-pager --no-ask-password stop "$peer" || exit 1
IFS=' ' read -r stopped last final extra < /run/form-stopped || exit 1
[ "$last" = 1/3 ] && [ "$final" = 64:64 ] && [ -z "$extra" ] || exit 1
[ "$stopped" -gt 1 ] && [ "$stopped" != "$$" ] && [ "$started" != "$stopped" ] || exit 1
idle=$(/usr/bin/systemctl --system --no-pager show --property=ActiveState --value "$peer") || exit 1
[ "$idle" = inactive ] || exit 1
printf 'FORM PID1 CMD %s\\n' "$cmd" > /dev/console
printf 'FORM PID1 BUS %s\\n' "$reply" > /dev/console
printf 'FORM PID1 JOB %s %s %s %s %s %s %s %s\\n' "$active" "$started" "$idle" "$stopped" "$first" "$last" "$initial" "$final" > /dev/console
echo FORM PID1 TARGET "$$" > /dev/console
echo FORM CONTROL DONE > /dev/console
''',
        units + 'form-check.service': b'''[Unit]
Description=Guest PID 1 sentinel
DefaultDependencies=no
After=form-check.target
[Service]
Type=oneshot
StandardOutput=null
StandardError=null
ExecStart=/bin/sh /etc/form-control.sh
RemainAfterExit=yes
'''}


def normalize(data):
    return re.sub(rb'\x1b\[[0-9;]*m', b'', data).replace(b'\r', b'')


def _records(data, prefix, keys):
    clean = normalize(data)
    ends = list(linux_control._TERMINAL.finditer(clean))
    lines = [line for line in clean.splitlines() if line.startswith(prefix)]
    if (len(ends) != 1 or len(lines) != len(keys) or
            any(line.startswith(prefix) for line in clean[ends[0].end():].splitlines())):
        raise ValueError('incomplete boot measurement')
    out = {}
    for key, line in zip(keys, lines):
        match = re.fullmatch(prefix + key.encode() + rb'=([0-9a-f]{16})', line)
        if not match:
            raise ValueError(f'wrong measurement: {key}')
        out[key] = int.from_bytes(bytes.fromhex(match[1].decode()), 'big', signed=True)
    return out


def records(data):
    return _records(data, b'BOOT ', KEYS)


def mounts(data):
    return _records(data, b'MOUNT ', MOUNTS)


def sockets(data):
    return _records(data, b'SOCKET ', SOCKETS)


def devices(data):
    return _records(data, b'DEVICE ', DEVICES)


def routes(data):
    return _records(data, b'ROUTE ', ROUTES)


def notices(data):
    return _records(data, b'NOTICE ', NOTICES)


def tty(data):
    return _records(data, b'TTY ', TTY)


def locks(data):
    return _records(data, b'LOCK ', LOCKS)


def groups(data):
    return _records(data, b'GROUP ', GROUPS)


def runtime(data):
    return _records(data, b'RUNTIME ', RUNTIME)


def tmpfs_quota(data, *, linux):
    # Identical observer, different usable RAM. Linux rounds size=20% up
    # to a page. Form must never allocate a partial page beyond its budget.
    counts = _records(data, b'RUNFS ', ('pages', 'blocks'))
    ordered = [line.partition(b'=')[0] for line in normalize(data).splitlines()
               if line.startswith((b'RUNFS ', b'RUNTIME mounts=', b'RUNTIME fs='))]
    if ordered != [b'RUNTIME mounts', b'RUNFS pages', b'RUNFS blocks', b'RUNTIME fs']:
        raise ValueError('misplaced /run quota')
    pages = counts['pages']
    expected = (pages + 4) // 5 if linux else pages // 5
    if not 10 <= pages <= 1536 * 256 or counts['blocks'] != expected:
        raise ValueError(f'unexpected /run quota: {counts}, expected {expected} blocks')
    return counts


def firmware(data):
    return _records(data, b'FW ', workbench.VECTORS)


def native_vectors(data):
    return _records(data, b'NX ', handoff.VECTORS)


def protocols(data):
    return _records(data, b'IO ', platform_io.VECTORS)


# Only empty mount points and test directories. No synthetic device nodes,
# expected data files, host state or other substitutes for kernel behavior.
POINTS = ('/sys', '/proc', '/run', '/newroot')
PROBES = {
    'firmware': (workbench.observer, (), firmware, workbench.VECTORS),
    'handoff': (handoff.observer, (), native_vectors, handoff.VECTORS),
    'protocols': (platform_io.observer, (), protocols, platform_io.VECTORS),
    'abi': (efi_kernel.observer, POINTS, records, dict.fromkeys(KEYS, 0) | {'pid': 1}),
    'mounts': (efi_kernel.mount_observer, POINTS, mounts, MOUNTS),
    'sockets': (efi_kernel.socket_observer, ('/tmp', *POINTS), sockets, SOCKETS),
    'devices': (efi_kernel.device_observer, ('/proc', '/sys', '/run'), devices, DEVICES),
    'notices': (efi_kernel.notice_observer, ('/tmp',), notices, NOTICES),
    'tty': (efi_kernel.tty_observer, (), tty, TTY),
    'locks': (efi_kernel.lock_observer, (), locks, LOCKS),
    'routes': (efi_kernel.route_observer, ('/tmp', '/proc', '/run', '/sys'), routes, ROUTES),
    'groups': (efi_kernel.group_observer, ('/proc', '/sys'), groups, GROUPS),
    'runtime': (efi_kernel.runtime_observer, ('/proc', '/run'), runtime, RUNTIME),
}


def shell(data):
    clean = normalize(data)
    markers = (b'ARCH PID=1', b'ARCH EARLY 1 from-early', b'ARCH CONSOLE', b'ARCH PIPE', b'FORM CONTROL DONE')
    if not all(clean.splitlines().count(x) == 1 for x in markers):
        raise ValueError('missing shell, console, pipe or completion')
    def field(expr):
        fields = re.findall(expr, clean, re.M)
        if len(fields) != 1:
            raise ValueError(f'missing or ambiguous guest field {expr!r}')
        return fields[0].decode()
    return dict(uid=int(field(rb'^ARCH UID=([0-9]+)$')),
                release=field(rb'^ARCH RELEASE=([^\n]+)$'),
                systemd=field(rb'^systemd ([0-9]+ \([^\n]+\))$'))


def _challenge(value):
    if not isinstance(value, str) or not re.fullmatch('[0-9a-f]{32}', value):
        raise ValueError('expected a fresh 128-bit disk challenge')
    return value.encode('ascii')


def system_tree(files, challenge):
    """Move the init entry onto the selected subvolume. No ramdisk fallback."""
    if set(files).intersection(('/initrd', '/sbin/init', '/etc/form-root',
                                '/not-selected', '/not-home', '/not-log')):
        raise ValueError('reserved system tree path')
    tree = dict(files)
    # No helper or script runs as PID 1. Exercise the installed aliases,
    # ELF interpreter path and actual service manager's default unit lookup.
    if not tree.pop('/init').startswith(b'#!/bin/sh\nexec /usr/lib/systemd/systemd '):
        raise ValueError('unexpected system image')
    tree['/usr/bin/bash'] = tree.pop('/bin/sh')
    loader = tree.pop(arch_userspace.LOADER)
    target = '/usr/lib/' + arch_userspace.LOADER.rsplit('/', 1)[1]
    if tree.setdefault(target, loader) != loader:
        raise ValueError('conflicting dynamic loader aliases')
    for name, to in root_media.ALIASES.items():
        if name in tree:
            raise ValueError('alias conflicts with system file')
        tree[name] = linux_control.Link(to)
    tree['/dev'] = None
    tree['/etc/form-root'] = _challenge(challenge) + b'\n'
    probe = root_probe.install(tree, _challenge(challenge))
    # Exercise the actual multi-leaf tree and sorted newc output with more
    # records than fit in the old linear index or the two-MiB zero prefix.
    prefix = '/usr/share/form-control/'
    if any(path == prefix[:-1] or path.startswith(prefix) for path in tree):
        raise ValueError('reserved catalog path')
    for index in range(1024):
        tree[f'{prefix}{index % 32:02}/{index:04}'] = f'item-{index:04}\n'.encode('ascii')
    entry = b"printf 'FORM PID1 CMD "
    script = tree['/etc/form-control.sh']
    if script.count(entry) != 1:
        raise ValueError('missing command line receipt')
    tree['/etc/form-control.sh'] = script.replace(entry, br'''[ -L /sbin ] && [ -L /usr/bin/init ] && [ -L /lib64 ] && [ -L /bin ] || exit 1
[ -L /etc/systemd/system/default.target ] && [ -x /sbin/init ] && [ ! -e /init ] && [ ! -e /initrd ] && [ ! -e /not-selected ] || exit 1
[ ! -e /not-home ] && [ ! -e /not-log ] || exit 1
IFS= read -r marker < /etc/form-root || exit 1
IFS= read -r disk_first < /usr/share/form-control/00/0000 || exit 1
IFS= read -r disk_last < /usr/share/form-control/31/1023 || exit 1
[ "$disk_first" = item-0000 ] && [ "$disk_last" = item-1023 ] || exit 1
''' + probe + br'''IFS=' ' read -r before idle_time < /proc/uptime || exit 1
/usr/bin/sleep 31 || exit 1
late=$(/usr/bin/systemctl --system --no-pager --no-ask-password show --property=ActiveState "$peer") || exit 1
[ "$late" = ActiveState=inactive ] || exit 1
IFS=' ' read -r after idle_time < /proc/uptime || exit 1
printf '\nFORM LIVE %s %s %s %s %s %s\n' "$$" "$before" "$after" "$marker" "$peer" "$late" > /dev/console
printf 'FORM PID1 ROOT %s\n' "$marker" > /dev/console
''' + entry)
    return tree


def service(data, *, challenge=None, fsid=None, linux_nvme_root=False):
    # Strip systemd styling for marker counts, never for receipt matching.
    clean = normalize(data)
    manager = b'running in system mode'
    target = b'Reached target Form control target.'
    if any(clean.count(key) != 1 for key in
           (manager, target, b'FORM PID1 CMD', b'FORM PID1 BUS',
            b'FORM PID1 JOB', b'FORM PID1 TARGET', b'FORM CONTROL DONE')):
        return False
    if clean.count(b'FORM PID1') != (4 if challenge is None else 5):
        return False
    if challenge is None:
        if fsid is not None or linux_nvme_root:
            return False
        first = b'FORM PID1 CMD'
        prefix = rb'(?m)^'
        expected = b'initrd=\\initramfs-linux.img ' + boot_volume.CMDLINE.encode()
    else:
        first = b'FORM PID1 ROOT'
        prefix = rb'(?m)^FORM PID1 ROOT ' + _challenge(challenge) + rb'\r?\n'
        if linux_nvme_root and fsid is None:
            return False
        expected = (linux_control.linux_nvme.cmdline(fsid) if linux_nvme_root else
                    boot_volume.root_options(fsid)).encode('ascii')
    match = re.search(prefix + rb'FORM PID1 CMD ' + re.escape(expected) +
                      rb'\r?\nFORM PID1 BUS Id=form-check\.target\r?\nActiveState=active'
                      rb'\r?\nFORM PID1 JOB active ([1-9][0-9]{0,6}) inactive ([1-9][0-9]{0,6}) 1/3 1/3 64:64 64:64'
                      rb'\r?\nFORM PID1 TARGET ([1-9][0-9]{0,6})\r?\nFORM CONTROL DONE\r?\n', data)
    # The sentinel and both PID 1 children are three distinct, non-init processes.
    return bool(match and len({b'1', *match.groups()}) == 4 and
                clean.index(manager) < clean.index(target) < clean.index(first))


_STAMP = rb'((?:0|[1-9][0-9]{0,9})\.[0-9]{2})'
_LIVE = re.compile(
    rb'(?m)^FORM LIVE ([1-9][0-9]{0,6}) ' + _STAMP + b' ' + _STAMP +
    rb' ([a-f0-9]{32}) (form-peer\.service) (ActiveState=inactive)\r?\n'
    rb'FORM PID1 ROOT \4\r?\n')


def live_service(data, challenge, *, fsid=None, linux_nvme_root=False):
    """Require a fresh second manager exchange beyond the archive tick limit."""
    if not isinstance(data, bytes) or not service(
            data, challenge=challenge, fsid=fsid, linux_nvme_root=linux_nvme_root):
        raise ValueError('inconsistent direct-root service receipt')
    if not root_probe.check(data, _challenge(challenge)):
        raise ValueError('missing or ambiguous file metadata receipt')
    clean = re.sub(rb'\x1b\[[0-?]*[ -/]*[@-~]', b'', data).replace(b'\r', b'')
    match = _LIVE.search(data)
    if (not match or clean.count(b'FORM LIVE') != 1 or match[4] != _challenge(challenge) or
            not 0 <= clean.find(b'Reached target Form control target.') < clean.index(b'FORM LIVE') or
            b'FORM PID1 TARGET ' + match[1] + b'\n' not in data.replace(b'\r\n', b'\n')):
        raise ValueError('missing or ambiguous live receipt')
    before, after = (int(stamp.replace(b'.', b'')) for stamp in match.group(2, 3))
    if before <= 0 or after - before < 3100:
        raise ValueError('invalid guest uptime interval')
    return dict(before_cs=before, after_cs=after, pid=int(match[1]), challenge=challenge,
                unit=match[5].decode(), reply=match[6].decode())


def check_display(work, linux, loader, flat, initrd, archive, bar=0x80000000):
    # Same exact binary and archive as the headless test. Demand both an
    # independent scanout and the guest's fd, ioctl and copy receipts.
    keys = scanout.keyset()
    challenge = scanout.packed(keys)
    reference, reference_screen = linux_control.boot_display(
        linux, initrd, work, expanded=archive, keys=keys, expected_bar=bar)
    expected = routes(reference)
    # Do not expose a physical address to the application. Read the actual
    # BAR from the independent monitor, not from this ioctl reply.
    if (expected != {**ROUTES, 'frame': 1, 'bar': 0, 'ready': 1, 'keys': challenge} or
            reference_screen['bar'] != bar or
            reference_screen['injected'] != challenge):
        raise RuntimeError(f'Linux display control failed: {expected}')
    code, output, err, log, screen = efi_guest.boot_display(
        work, loader, flat, initrd, expanded=archive, keys=keys, expected_bar=bar)
    actual = routes(output)
    failures = []
    if code or err or any(actual[k] != expected[k] for k in ('frame', 'bar', 'ready', 'keys')):
        failures.append('display: guest framebuffer or evdev ABI mismatch')
    # This observer also runs the headless probes. A mount error is not a
    # pixel error, but every field remains mandatory in both display boots.
    failures.extend(f'display.{k}: Linux={expected[k]} Form={actual[k]}'
                    for k in expected if actual[k] != expected[k])
    if screen != reference_screen:
        failures.append('display: input injection, VGA geometry or visible test pattern mismatch')
    result = dict(cmdline=boot_volume.DISPLAY_CMDLINE, initrd_sha256=efi_kernel.digest(initrd),
                  linux=expected, linux_scanout=reference_screen, form=actual,
                  form_scanout=screen, form_exit=code)
    if failures:
        result['guest_tail'] = normalize(output + err + log)[-768:].decode(errors='replace')
    return result, failures


def check_terminal(work, linux, loader, flat, files, *, immediate=False, editing=False, nano=False):
    # Exact same real service and root bytes on both sides. Choose the line
    # only after sealing the archive. Use the relocated aperture, not the
    # direct-map shortcut, and keep the serial channel output-only.
    if any(type(flag) is not bool for flag in (immediate, editing, nano)) or sum((immediate, editing, nano)) > 1:
        raise ValueError('conflicting terminal modes')
    control, label = console_line, 'terminal'
    if nano:
        control, label = console_nano, 'terminal_nano'
        files = {**files, **arch_userspace.nano_tools()}
    elif editing:
        control, label = console_edit, 'terminal_edit'
        files = {**files, **arch_userspace.editor_tools()}
    elif immediate:
        control, label = console_byte, 'terminal_bytes'
        files = {**files, **arch_userspace.console_tools()}
    files = {**files, '/etc/form-control.sh': control.COMMAND}
    initrd, archive = carrier(label, files, work)
    bar = 0xc0000000
    keys = control.Prompt()
    reference, baseline = linux_control.boot_display(
        linux, initrd, work, expanded=archive, keys=keys, expected_bar=bar)
    expected = keys.receipt(reference if immediate or editing or nano else normalize(reference))
    if baseline['injected'] != expected or baseline['bar'] != bar:
        raise RuntimeError('Linux terminal control failed')
    code, output, err, log, screen = efi_guest.boot_display(
        work, loader, flat, initrd, expanded=archive, keys=keys, expected_bar=bar)
    failures = []
    try:
        actual = keys.receipt(output + err if immediate or editing or nano else normalize(output + err))
    except ValueError as exc:
        actual = None
        failures.append(f'terminal: {exc}')
    if ({k: screen[k] for k in ('width', 'height', 'bar', 'injected')} != baseline or
            screen.get('pixels') != 256000 or not re.fullmatch('[0-9a-f]{64}', screen.get('text_sha256', ''))):
        failures.append('terminal: input, image or geometry mismatch')
    if code != 124 or log != b'Form Kernel: x86_64\nForm Kernel: tick limit\n':
        failures.append('terminal: initrd job did not expire at the tick limit')
    result = dict(cmdline=boot_volume.DISPLAY_CMDLINE, initrd_sha256=efi_kernel.digest(initrd),
                  linux=expected, linux_scanout=baseline, form=actual,
                  form_scanout=screen, form_exit=code)
    if immediate and not failures:
        result.update(silent_token=keys.token, literal_keys=['ctrl-d', 'ctrl-u', 'backspace'],
                      silent_pixels=screen['pixels'])
    if failures:
        result['guest_tail'] = normalize(output + err + log)[-768:].decode(errors='replace')
    return result, failures


def check_root(work, linux, loader, flat, files):
    # Identical Btrfs bytes and fresh @ challenge in six private GPTs.
    # The no-initrd Linux control uses PARTUUID and built-in virtio-blk.
    # The second Linux control adds only an early driver archive for NVMe.
    d = work / 'disk-root'
    d.mkdir(mode=0o700)
    challenge = os.urandom(16).hex()
    records = system_tree(files, challenge)
    tree = chunk_linux.allocate(d, records)
    with boot_volume._regular(tree.partition, 'rb') as source:
        leaves, chunks, charged = chunk_fixture.inspect(source)
    control = linux_control.boot_root(linux, d, tree)
    baseline = live_service(control, challenge)
    first, count, disk_bytes, _, _ = boot_volume._layout(direct=True)
    result = dict(disk_bytes=disk_bytes, logical_sector_bytes=512,
                  esp_sectors=count, root_lba=first + count,
                  filesystem_bytes=tree.partition.stat().st_size,
                  filesystem_sparse_sha256=tree.digest, input_paths=len(records),
                  chunk_leaves=leaves, chunks=chunks, device_bytes_used=charged,
                  tree_sha256=efi_kernel.digest(tree.archive),
                  tree_bytes=len(tree.archive), initrd=False, cmdline=boot_volume.ROOT_OPTIONS,
                  linux_virtio=True, linux_live=baseline, form_root='immutable disk snapshot with volatile VFS')
    failures = []
    selected = tree.by_uuid()
    reference, early = linux_control.boot_nvme(linux, d, selected, challenge)
    result['linux_nvme_uuid'] = dict(
        cmdline=linux_control.linux_nvme.cmdline(selected.selector),
        initrd_sha256=early, initrd=True,
        live=live_service(reference, challenge, fsid=selected.selector, linux_nvme_root=True))
    for nvme, key, candidate in ((False, 'form_virtio', tree), (True, 'form_nvme', tree),
                                 (True, 'form_nvme_uuid', selected)):
        out, err, log = efi_guest.observe_root(d, loader, flat, candidate, nvme=nvme)
        report = dict(service=False, form_exit=None, stopped_by_harness=True,
                      cmdline=boot_volume.root_options(candidate.selector))
        result[key] = report
        try:
            report['live'] = live_service(out + err, challenge, fsid=candidate.selector)
            report['service'] = True
        except ValueError as exc:
            failures.append(f'{key}: {exc}')
            report['tail'] = normalize(out + err + log)[-768:].decode(errors='replace')
    # An explicit refusal is evidence of a blocker, not writable-root support.
    # Change just the ro token on the same generated FSID and sealed filesystem.
    reason = efi_guest.writable_control(d, loader, flat, selected)
    result['form_nvme_rw_control'] = dict(
        cmdline=boot_volume.root_options(selected.selector, reject_rw=True),
        rejected_at=reason, writable_root=False)
    return result, failures


def _images(work, pkg):
    (work / 'loader').mkdir()
    loader = efi_kernel.loader(pkg.parents[1], work / 'loader')
    return loader, efi_kernel.supervisor(pkg)


def _observer(work, pkg, name):
    build, dirs, parse, _ = PROBES[name]
    stage = work / name
    stage.mkdir()
    files = {'/init': build(pkg.parents[1], stage), **dict.fromkeys(dirs)}
    if name == 'routes':
        files['/mnt-id'] = b'base'
        files['/spare'] = b'spare'
    return files, parse


def rendering(data, signature):
    """The caller must have read its pixels before reporting a successful exit."""
    lines = normalize(data).split(b'\n')
    prefixes = (b'WAYLAND', b'X11', b'DESKTOP', b'FORM CONTROL DONE')
    if signature == desktop.GTK:
        prefixes += (b'GTK',)
    records = [line for line in lines if line.startswith(prefixes)]
    expected = [signature, b'DESKTOP status=0', b'FORM CONTROL DONE']
    if records != expected or b'\n'.join(expected) + b'\n' not in normalize(data):
        raise ValueError(f'incomplete desktop observation: {records!r}')
    pixels = {desktop.WAYLAND: 2048, desktop.X11: 768, desktop.GTK: 2 * 64 * 32}
    return {'pixels': pixels[signature], 'receipt': signature.decode('ascii')}


DESKTOP = {
    'wayland': (desktop.wayland, desktop.WAYLAND),
    'x11': (desktop.x11, desktop.X11),
    'gtk': (desktop.gtk, desktop.GTK),
}


def _desktop(work, name):
    build, signature = DESKTOP[name]
    stage = work / name
    stage.mkdir()
    return build(stage), lambda data: rendering(data, signature)


def _inputs(work, pkg):
    loader, flat = _images(work, pkg)
    cases = {name: _observer(work, pkg, name) for name in PROBES}
    cases.update({name: _desktop(work, name) for name in DESKTOP})
    arch = arch_userspace.files()
    cases['arch'] = ({'/init': ARCH_INIT, **arch}, shell)
    cases['links'] = (link_files(arch), links)
    cases['hardlinks'] = hard_init.case(arch_userspace.hard_files())
    cases['systemd'] = (init_files(arch), service)
    return loader, flat, cases


def carrier(name, files, work):
    archive = (linux_control.newc(files, groups=hard_init.GROUPS) if name == 'hardlinks'
               else linux_control.newc(files))
    if name == 'gtk':
        # Both boot paths validate plain newc when expanded is None.
        return archive, None
    if name == 'arch':
        return linux_control.early_frame(work, archive)
    return linux_control.zstd(work, archive), archive


def check_entry(work, loader, flat, initrd, archive, want):
    code, out, err, _ = efi_guest.identity_control(work, loader, flat, initrd, expanded=archive)
    if code or err or records(out) != want:
        raise RuntimeError('direct EFI positive control did not match the Linux ABI results')
    return dict(with_tcg_signature='ABI matched', without_tcg_signature='EFI_UNSUPPORTED',
                without_i8042='EFI_UNSUPPORTED', duplicate_madt='EFI_UNSUPPORTED')


def check(work, pkg):
    host = os.uname().release
    linux = linux_control._KERNEL
    kernel = pkg / 'form-kernel.elf'
    images = (linux, kernel, linux_control._OVMF, boot_volume._BOOT)
    fingerprints = {path.name: efi_kernel.digest(path.read_bytes()) for path in images}
    if fingerprints[boot_volume._BOOT.name] != boot_volume._DIGEST:
        raise RuntimeError('unreviewed systemd-boot image')
    loader, flat, cases = _inputs(work, pkg)
    uefi = firmware_boot.check(work / 'firmware')
    native = native_boot.check(work / 'handoff')
    results = {}
    failures = []
    for name, (files, parse) in cases.items():
        # Exact same bytes on both sides. These are always freshly made
        # fixtures, not an image scraped from the actual boot partition.
        initrd, archive = carrier(name, files, work)
        reference = linux_control.boot(linux, initrd, work, expanded=archive)
        want = parse(reference)
        if ((name == 'systemd' and not want) or
                (name in PROBES and want != PROBES[name][3]) or
                (name == 'arch' and (want['release'] != host or want['uid'] != 0))):
            raise RuntimeError(f'Linux control failed: {name} {want}')
        status, out, err, log = efi_guest.boot(work, loader, flat, initrd, expanded=archive)
        if archive is None:
            archive = initrd  # Plain carrier is itself the newc evidence.
        result = dict(initrd_sha256=efi_kernel.digest(initrd), initrd_bytes=len(initrd),
                      newc_sha256=efi_kernel.digest(archive), newc_bytes=len(archive),
                      linux=want, form_exit=status)
        results[name] = result
        if name == 'runtime':
            result['linux_tmpfs'] = tmpfs_quota(reference, linux=True)
            if status == 0:
                try:
                    result['form_tmpfs'] = tmpfs_quota(out, linux=False)
                except ValueError as exc:
                    failures.append(f'runtime: {exc}')
        if name == 'systemd':
            # Unlike direct disk boots, archive jobs must still be metered.
            got = service(out + err)
            result['metered'] = status == 124 and log == b'Form Kernel: x86_64\nForm Kernel: tick limit\n'
            if not got or not result['metered']:
                failures.append('initrd systemd did not run the target service and expire at the tick limit')
        elif status != 0:
            got = None
            failures.append(f'{name}: Form guest exited {status}')
        else:
            got = parse(out)
            if name in PROBES:
                failures.extend(f'{name}.{k}: Linux={want[k]} Form={got[k]}' for k in want if want[k] != got[k])
            elif name in DESKTOP:
                if got != want or err:
                    failures.append(f'{name}: desktop mismatch or unexpected diagnostic {err[-240:]!r}')
            elif name in ('links', 'hardlinks'):
                failures.extend(f'{name}.{k}: Linux={want[k]} Form={got[k]}' for k in want if want[k] != got[k])
            elif (want['uid'], want['systemd']) != (got['uid'], got['systemd']):
                failures.append('Arch init identity or systemd binary mismatch')
        result['form'] = got
        if got is None or (name == 'systemd' and not got):
            result['guest_tail'] = normalize(out + err + log)[-768:].decode(errors='replace')
        if name == 'abi':
            result['direct_efi_control'] = check_entry(work, loader, flat, initrd, archive, want)
        if name == 'routes':
            for label, bar in (('display', 0x80000000), ('display_high', 0xc0000000)):
                results[label], errors = check_display(work, linux, loader, flat, initrd, archive, bar)
                failures.extend(f'{label}: {error}' for error in errors)
    results['terminal_edit'], errors = check_terminal(
        work, linux, loader, flat, cases['systemd'][0], editing=True)
    failures.extend(errors)
    results['terminal_bytes'], errors = check_terminal(
        work, linux, loader, flat, cases['systemd'][0], immediate=True)
    failures.extend(errors)
    results['terminal'], errors = check_terminal(work, linux, loader, flat, cases['systemd'][0])
    failures.extend(errors)
    results['disk_root'], errors = check_root(work, linux, loader, flat, cases['systemd'][0])
    failures.extend(errors)
    for path in images:
        if efi_kernel.digest(path.read_bytes()) != fingerprints[path.name]:
            raise RuntimeError(f'changed during comparison: {path.name}')
    return dict(running_release=host, linux_cmdline=linux_control._CMDLINE,
                boot='OVMF, systemd-boot, Type #1, Zstandard newc (+ early cpio for Arch), plain newc for GTK, direct Btrfs, one TCG vCPU',
                images=fingerprints, uefi_workbench=uefi, uefi_native=native,
                cases=results, incompatibilities=failures,
                qualification='blocked' if failures else 'guest tests only', **BOUNDARY,
                untested=['physical EFI and secure boot policy', 'physical NVMe and installed Btrfs root, recovery and writes',
                          'physical multicore, interrupts and power management',
                          'physical graphics, input, audio and wireless',
                          'full installed userspace and workload continuity'])


def main():
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 -B scripts/xps/compare.py')
    # Only lower the priority of this diagnostic and its new children.
    os.nice(19)
    try:
        with tempfile.TemporaryDirectory(prefix='form-xps-compare-',
                                         dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            report = check(work, guest_build.kernel_build(work))
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        print(json.dumps(dict(qualification='not established', error=str(exc), **BOUNDARY)))
        return 2
    print(json.dumps(report, indent=2, sort_keys=True))
    return int(bool(report['incompatibilities']))


if __name__ == '__main__':
    sys.exit(main())
