"""Closed, inert transformations for the two synthetic Q35 fixtures."""
from pathlib import Path
import re

_BASE = (
    '/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults', '-no-reboot',
    '-machine', 'q35', '-accel', 'tcg,thread=single', '-cpu', 'max', '-m', '1536',
    '-smp', '1', '-bios', Path('/usr/share/edk2/x64/OVMF.4m.fd'), '-display', 'none',
    '-nic', 'none', '-monitor', 'none', '-serial', 'file:serial', '-debugcon', 'file:wire',
    '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
    '-drive', 'file=nvme.raw,format=raw,if=none,id=boot,snapshot=on')
_BOOT = (*_BASE, '-device', 'nvme,drive=boot,serial=FORMTCG,bootindex=1,bus=pcie.0,addr=0x5')
_MEDIA = (*_BASE, '-drive', 'file=persist.raw,format=raw,if=none,id=data,cache=writethrough',
          '-device', 'nvme,serial=FORMTCG-VOLUME-00001,id=ctrl,bus=pcie.0,addr=0x5',
          '-device', 'nvme-ns,drive=boot,bus=ctrl,nsid=1,bootindex=1',
          '-device', 'nvme-ns,drive=data,bus=ctrl,nsid=2')
_ROUTES = {'moved': b'Pci(0x9,0x0)', 'bridge': b'Pci(0x6,0x0)/Pci(0x0,0x0)',
           'bridge-high': b'Pci(0x7,0x0)/Pci(0x0,0x0)', 'duplicate': b'Pci(0x5,0x0)'}


def _route(case):
    if type(case) is not str or case not in _ROUTES:
        raise ValueError('unknown topology')
    return _ROUTES[case]


def reroute(cmd, case):
    _route(case)
    if type(cmd) is not list or len(cmd) not in (len(_BOOT), len(_MEDIA)):
        raise ValueError('invalid command')
    result = cmd.copy()
    expected = _BOOT if len(result) == len(_BOOT) else _MEDIA
    if any(type(a) is not type(b) or a != b for a, b in zip(result, expected)):
        raise ValueError('not a pristine synthetic fixture')
    if case == 'duplicate':
        return result + ['-device', 'nvme,serial=FORMTCG-DUP,id=extra,bus=pcie.0,addr=0x9']
    i = len(_BASE) + (1 if expected is _BOOT else 3)
    bus = 'pcie.0,addr=0x9' if case == 'moved' else 'up,addr=0x0'
    result[i] = result[i].split('bus=')[0] + 'bus=' + bus
    if case in ('bridge', 'bridge-high'):
        # These two Q35 profiles place BAR0 at 2 GiB and 3 GiB. Use
        # distinct root ports so an earlier transcript cannot pass.
        port = 6 if case == 'bridge' else 7
        if port == 7:
            result[result.index('-m') + 1] = '2560'
        result[i-1:i-1] = ['-device', f'pcie-root-port,id=up,bus=pcie.0,addr=0x{port},chassis=1,slot={port}']
    return result


def verify(serial: bytes, case):
    _verify(serial, _route(case))


def verify_transfer(serial: bytes):
    _verify(serial, b'Pci(0x5,0x0)')


def _verify(serial: bytes, route):
    if type(serial) is not bytes or len(serial) > 8192:
        raise ValueError('invalid serial capture')
    if re.search(rb'exception|failed|error|unsupported|no bootable|security violation|assert', serial, re.I):
        raise ValueError('firmware error')
    marker = b'BdsDxe: starting'
    suffix = b' from PciRoot(0x0)/' + route + b'/NVMe(0x1,00-00-00-00-00-00-00-00)'
    if serial.count(marker) != 1 or not re.search(
            rb'^BdsDxe: starting Boot[0-9A-F]{4} "[ !#-~]{1,256}"' + re.escape(suffix) + rb'\r?\n',
            serial, re.M):
        raise ValueError('missing or ambiguous NVMe start')


# Q35 firmware and the reader each enable and quiesce the controller once.
# Observe a fixed snapshot only: 96 MiB ESP, 256 MiB root, two 1 MiB gaps.
_SECTORS = 354 * 2048
_ON = b'pci_nvme_mmio_start_success setting controller enable bit succeeded'
_OFF = b'pci_nvme_mmio_stopped cleared controller enable bit'
_READ = re.compile(rb'pci_nvme_read cid (0|[1-9][0-9]{0,4}) nsid 1 nlb ([1-9][0-9]{0,2}) '
                   rb'count ([1-9][0-9]{0,4}) lba 0x(0|[1-9a-f][0-9a-f]{0,4})')


def _width(mdts):
    # The tested emulator refuses mdts=0 before power-on (IOV_MAX).
    if type(mdts) is not int or not 1 <= mdts <= 4:
        raise ValueError('unexpected MDTS fixture')
    return 4096 << mdts


def transfer(cmd, mdts):
    _width(mdts)
    if (type(cmd) is not list or len(cmd) != len(_BOOT) or
            any(type(a) is not type(b) or a != b for a, b in zip(cmd, _BOOT))):
        raise ValueError('expected pristine snapshot controller')
    cmd = cmd.copy()
    cmd[-1] += f',mdts={mdts}'
    for event in ('read', 'mmio_start_success', 'mmio_stopped', 'err_mdts'):
        cmd.extend(('-trace', 'enable=pci_nvme_' + event))
    return cmd


def pages(trace, mdts):
    """Return the ordered 4 KiB LBAs of the native (second) epoch only."""
    limit = _width(mdts)
    if type(trace) is not bytes or len(trace) > 1 << 20 or not trace.endswith(b'\n'):
        raise ValueError('invalid transfer trace')
    phase = 0
    result = []
    firmware = bulk = False
    for line in trace[:-1].split(b'\n'):
        if phase < 4 and line == (_ON, _OFF, _ON, _OFF)[phase]:
            phase += 1
            continue
        row = _READ.fullmatch(line)
        if phase not in (1, 3) or not row:
            raise ValueError('unexpected read or controller event')
        cid, blocks, count = map(int, row.groups()[:3])
        lba = int(row[4], 16)
        if cid > 65535 or blocks * 512 != count or count > limit or lba + blocks > _SECTORS:
            raise ValueError('read exceeds transfer or media bounds')
        if phase == 1:
            firmware = True
            continue
        if cid or lba % 8 or blocks not in (8, 128):
            raise ValueError('invalid native read')
        bulk |= blocks == 128
        result.extend(range(lba, lba + blocks, 8))
    tables = [0, 8, 16, 24, 32, *range(_SECTORS - 40, _SECTORS, 8)]
    if phase != 4 or not firmware or result[:10] != tables or len(result) <= 10 or bulk != (mdts == 4):
        raise ValueError('incomplete firmware, GPT or transfer evidence')
    return tuple(result)
