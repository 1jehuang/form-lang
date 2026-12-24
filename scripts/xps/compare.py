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
    from . import arch_userspace, efi_guest, efi_kernel, guest_build, linux_control
else:
    import arch_userspace, efi_guest, efi_kernel, guest_build, linux_control

KEYS = ('pid uid opath_sys mount_proc mount_sysfs mount_tmpfs mount_cgroup2 self_status mounts '
        'block controllers unix_dgram uevent inet_stream newroot_dir').split()
MAGIC = dict(proc=0x9fa0, sysfs=0x62656572, tmpfs=0x01021994, cgroup2=0x63677270)
MOUNTS = dict(pid=1, uid=0, **{'mount_' + fs: 0 for fs in MAGIC},
              **{call + '_' + fs: magic for fs, magic in MAGIC.items() for call in ('statfs', 'fstatfs')},
              ids=1, status=1, mounts=1, procs=1, run=1, proc_create=-2)
SOCKETS = dict(pid=1, uid=0, names=1, data=1, reuse=1, path=1, netlink=1, event=1)
DEVICES = dict(pid=1, uid=0, proc=1, link=1, sys=1, dev=1, shm=1, run=1, cgroup=1, stale=1)
ARCH_INIT = br'''#!/bin/sh
set -eu
printf 'ARCH PID=%s\n' "$$"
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
        '/etc/form-control.sh': b'''#!/bin/sh
set -eu
[ "$PPID" = 1 ] && [ "$$" -gt 1 ] || exit 1
[ -r /proc/1/status ] && [ -r /sys/fs/cgroup/cgroup.controllers ] || exit 1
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


def shell(data):
    clean = normalize(data)
    markers = (b'ARCH PID=1', b'ARCH CONSOLE', b'ARCH PIPE', b'FORM CONTROL DONE')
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


def service(data):
    clean = normalize(data)
    match = re.search(rb'(?m)^FORM PID1 TARGET ([1-9][0-9]*)\nFORM CONTROL DONE\n', clean)
    return bool(match and int(match[1]) > 1 and b'running in system mode' in clean[:match.start()] and
                b'Reached target Form control target.' in clean[:match.start()])


def _inputs(work, pkg):
    root = pkg.parents[1]
    for name in ('loader', 'observer', 'mounts', 'sockets', 'devices'):
        (work / name).mkdir()
    loader = efi_kernel.loader(root, work / 'loader')
    observer = efi_kernel.observer(root, work / 'observer')
    client = efi_kernel.mount_observer(root, work / 'mounts')
    ipc = efi_kernel.socket_observer(root, work / 'sockets')
    devices_init = efi_kernel.device_observer(root, work / 'devices')
    flat = efi_kernel.supervisor(pkg)
    arch = arch_userspace.files()
    # Seed only directories. No positive evidence file or mock devices.
    dirs = dict.fromkeys(('/sys', '/proc', '/run', '/newroot'))
    cases = {'abi': ({'/init': observer, **dirs}, records),
             'mounts': ({'/init': client, **dirs}, mounts),
             'sockets': ({'/init': ipc, '/tmp': None, **dirs}, sockets),
             'devices': ({'/init': devices_init, '/proc': None, '/sys': None, '/run': None}, devices),
             'arch': ({'/init': ARCH_INIT, **arch}, shell),
             'systemd': (init_files(arch), service)}
    return loader, flat, cases


def check(work, pkg):
    host = os.uname().release
    linux = linux_control._KERNEL
    kernel = pkg / 'form-kernel.elf'
    fingerprints = {str(path.name): efi_kernel.digest(path.read_bytes())
                    for path in (linux, kernel, linux_control._OVMF)}
    loader, flat, cases = _inputs(work, pkg)
    results = {}
    failures = []
    for name, (files, parse) in cases.items():
        # Exact same bytes on both sides. These are always freshly made
        # fixtures, not an image scraped from the actual boot partition.
        initrd = linux_control.newc(files)
        want = parse(linux_control.boot(linux, initrd, work))
        if ((name == 'systemd' and not want) or
                (name == 'abi' and (want['pid'] != 1 or any(want[k] for k in KEYS[1:]))) or
                (name == 'mounts' and want != MOUNTS) or
                (name == 'sockets' and want != SOCKETS) or
                (name == 'devices' and want != DEVICES) or
                (name == 'arch' and (want['release'] != host or want['uid'] != 0))):
            raise RuntimeError(f'Linux control failed: {name} {want}')
        status, out, err, log = efi_guest.boot(work, loader, flat, initrd)
        result = dict(initrd_sha256=efi_kernel.digest(initrd), linux=want, form_exit=status)
        results[name] = result
        if name == 'systemd':
            # A running service manager need not exit. A tick limit alone
            # does not prove anything about successful guest startup.
            got = service(out + err)
            if not got or status not in (0, 124):
                failures.append('systemd did not run the target service')
        elif status != 0:
            got = None
            failures.append(f'{name}: Form guest exited {status}')
        else:
            got = parse(out)
            if name in ('abi', 'mounts', 'sockets', 'devices'):
                failures.extend(f'{name}.{k}: Linux={want[k]} Form={got[k]}' for k in want if want[k] != got[k])
            elif (want['uid'], want['systemd']) != (got['uid'], got['systemd']):
                failures.append('Arch init identity or systemd binary mismatch')
        result['form'] = got
        if got is None or (name == 'systemd' and not got):
            result['guest_tail'] = normalize(out + err + log)[-768:].decode(errors='replace')
    for path in (linux, kernel, linux_control._OVMF):
        if efi_kernel.digest(path.read_bytes()) != fingerprints[path.name]:
            raise RuntimeError(f'changed during comparison: {path.name}')
    return dict(running_release=host, linux_cmdline=linux_control._CMDLINE,
                images=fingerprints, cases=results, incompatibilities=failures,
                qualification='blocked' if failures else 'guest tests only', physical_boot=False,
                untested=['physical EFI and secure boot policy', 'physical NVMe and installed Btrfs root, recovery and writes',
                          'multicore, interrupts and power management', 'graphics, input, audio and wireless',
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
        print(json.dumps(dict(qualification='not established', error=str(exc))))
        return 2
    print(json.dumps(report, indent=2, sort_keys=True))
    return int(bool(report['incompatibilities']))


if __name__ == '__main__':
    sys.exit(main())
