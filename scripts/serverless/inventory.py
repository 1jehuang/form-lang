"""Admit only the exact virtual device profile, on the same stopped QEMU.

No pathname, monitor listener or client-controlled commands. The connected
socketpair is created by the guardian. No cont command before all checks.
"""
from collections import Counter
import json
import re
import select
import time


class Refused(RuntimeError):
    pass


def check(cpus, disks, network, tree, kvm):
    if not isinstance(cpus, list) or len(cpus) != 1 or cpus[0].get('cpu-index') != 0:
        raise Refused('CPU count')
    if disks != []:
        raise Refused('block device')
    if not isinstance(network, str) or network.strip():
        raise Refused('network interface')
    if re.findall(r'dma_enabled = (\w+)', tree) != ['false']:
        raise Refused('firmware DMA')
    expected = Counter({'virtio-mmio': 8, 'ioapic': 1, 'isabus-bridge': 1,
                        'isa-debug-exit': 1, 'isa-pit': 1, 'isa-i8259': 2,
                        'isa-serial': 1, 'fw_cfg_io': 1})
    if kvm:
        expected['kvmclock'] = 1
    devices = Counter(re.findall(r'^\s*dev: ([^,\n]+),', tree, re.M))
    if devices != expected or tree.count('dev: ') != sum(expected.values()):
        raise Refused('device tree')


def admit(sock, watch, deadline, kvm):
    """Return cancellation/death events to the guardian without starting the VM."""
    requests = [('qmp_capabilities', {}), ('query-status', {}), ('query-kvm', {}),
                ('query-cpus-fast', {}), ('query-block', {}),
                ('human-monitor-command', {'command-line': 'info network'}),
                ('human-monitor-command', {'command-line': 'info qtree'}),
                ('query-memory-size-summary', {})]
    fd = sock.fileno()
    watch.register(fd, select.POLLIN)
    pending = bytearray()
    answers = []
    try:
        for index in range(-1, len(requests)):
            if index >= 0:
                op, args = requests[index]
                sock.sendall(json.dumps({'execute': op, 'arguments': args, 'id': index}).encode() + b'\n')
            while b'\n' not in pending:
                left = deadline - time.monotonic()
                if left <= 0:
                    return {}
                events = dict(watch.poll(int(left * 1000)))
                if set(events) != {fd}:
                    return events
                chunk = sock.recv(16384)
                if not chunk or len(pending) + len(chunk) > 262144:
                    raise Refused('incomplete QMP reply')
                pending.extend(chunk)
            line, _, pending = pending.partition(b'\n')
            reply = json.loads(line)
            if index == -1:
                if 'QMP' not in reply:
                    raise Refused('missing greeting')
            elif reply.get('id') != index or 'return' not in reply or 'error' in reply:
                raise Refused('unexpected QMP response')
            else:
                answers.append(reply['return'])
        _, status, accel, cpus, blocks, network, tree, memory = answers
        if status.get('running') is not False or status.get('status') != 'prelaunch':
            raise Refused('machine was not stopped at launch')
        if accel.get('enabled') is not kvm:
            raise Refused('accelerator mismatch')
        if memory.get('base-memory') != 32 * 1024**2 or memory.get('plugged-memory', 0) != 0:
            raise Refused('memory size')
        check(cpus, blocks, network, tree, kvm)
        events = dict(watch.poll(0))
        if events or time.monotonic() >= deadline:
            return events
        sock.sendall(b'{"execute":"cont"}\n')
        return None
    finally:
        watch.unregister(fd)
