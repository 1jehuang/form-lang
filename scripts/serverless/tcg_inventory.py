"""Offline test oracle, not an admission gate for a running guest.

The inventory is QEMU's report for a separate paused process, not evidence
about later boots, the contents of the kernel path, or physical hardware.
"""
from collections import Counter
import json
import re
import subprocess


def check_argv(argv, elf):
    """Check the whole launch, independently of isolation.command, before use."""
    expected = [
        'qemu-system-x86_64', '-no-user-config', '-nodefaults',
        '-machine', 'microvm,acpi=off,pcie=off,usb=off,pic=on,pit=on,rtc=off,mem-merge=off,dump-guest-core=off',
        '-global', 'fw_cfg_io.dma_enabled=off',
        '-cpu', 'qemu64,-apic', '-accel', 'tcg', '-icount', 'shift=5,sleep=off', '-smp', '1', '-m', '32M',
        '-display', 'none', '-monitor', 'none', '-serial', 'stdio',
        '-nic', 'none', '-no-reboot',
        '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
        '-kernel', str(elf),
    ]
    if argv != expected:
        raise ValueError('unexpected offline TCG argv')
    return argv


def check_inventory(argv, elf, *, directory=None):
    """Reject command drift before starting even the paused TCG probe."""
    check_paused(check_argv(argv, elf), directory)


def _probe(argv, directory):
    # Stop before firmware. Give private stdio to QMP instead of the UART.
    # Never send cont or publish a monitor socket.
    args = argv.copy()
    args[args.index('-serial') + 1] = 'null'
    args += ['-S', '-qmp', 'stdio']
    requests = [
        {'execute': 'qmp_capabilities'},
        {'execute': 'query-status'},
        {'execute': 'query-kvm'},
        {'execute': 'query-memory-size-summary'},
        {'execute': 'query-cpus-fast'},
        {'execute': 'query-block'},
        {'execute': 'human-monitor-command', 'arguments': {'command-line': 'info network'}},
        {'execute': 'human-monitor-command', 'arguments': {'command-line': 'info qtree'}},
        {'execute': 'quit'},
    ]
    data = ''.join(json.dumps(dict(request, id=i)) + '\n' for i, request in enumerate(requests))
    result = subprocess.run(args, cwd=directory, capture_output=True, text=True,
                            input=data, timeout=10, check=True)
    records = [json.loads(line) for line in result.stdout.splitlines()]
    if not records or not all(isinstance(r, dict) for r in records) or set(records[0]) != {'QMP'}:
        raise ValueError('missing QMP greeting')
    replies = [r for r in records[1:] if r.get('event') != 'SHUTDOWN']
    if len(replies) != len(requests) or any(
            set(r) != {'id', 'return'} or r['id'] != i for i, r in enumerate(replies)):
        raise ValueError('unexpected QMP response')
    return [r['return'] for r in replies]


def check_paused(argv, directory, *, kvm=False):
    """Raw probe also used for controlled test mutants and KVM acceptance."""
    _, status, accel, memory, cpus, blocks, network, tree, _ = _probe(argv, directory)
    if not all(isinstance(item, dict) for item in (status, accel, memory)):
        raise ValueError('unexpected QMP response')
    if status.get('running') is not False or status.get('status') != 'prelaunch':
        raise ValueError('not paused at launch')
    if accel.get('enabled') is not kvm:
        raise ValueError('accelerator mismatch')
    if memory.get('base-memory') != 32 * 1024**2 or memory.get('plugged-memory', 0) != 0:
        raise ValueError('memory size')
    if (not isinstance(cpus, list) or len(cpus) != 1 or
            not isinstance(cpus[0], dict) or cpus[0].get('cpu-index') != 0):
        raise ValueError('CPU count')
    if blocks != []:
        raise ValueError('block device')
    if not isinstance(network, str) or network.strip():
        raise ValueError('network interface')
    if not isinstance(tree, str) or re.findall(r'dma_enabled = (\w+)', tree) != ['false']:
        raise ValueError('firmware DMA')
    # Exact counts also reject devices nested under any virtio transport.
    devices = Counter(re.findall(r'^\s*dev: ([^,\n]+),', tree, re.M))
    expected = Counter({
        'virtio-mmio': 8, 'ioapic': 1, 'isabus-bridge': 1, 'isa-debug-exit': 1,
        'isa-pit': 1, 'isa-i8259': 2, 'isa-serial': 1, 'fw_cfg_io': 1,
    })
    if kvm:
        expected['kvmclock'] = 1
    if devices != expected or tree.count('dev: ') != sum(expected.values()):
        raise ValueError('device tree')
