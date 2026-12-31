"""Stopped, read-only observations of the disposable Arch Q35 guest."""
import os
import re
import struct
import time

if __package__:
    from . import ap_threads, efi_kernel as efi
else:
    import ap_threads
    import efi_kernel as efi

require = efi.require
_HIGH = 0xffffffff80000000
_MODES = {0x100: 'xAPIC', 0x200: 'x2APIC'}


def _memory(m, addr, size):
    # Only the disposable guest. This anonymous descriptor also services
    # screen capture and never names a disk or a host physical mapping.
    require(0 <= addr and 0 < size <= 0x90000 and addr + size <= 2560 << 20, 'bad guest range')
    fd = m.screen_fd
    os.ftruncate(fd, 0)
    m.cmd('pmemsave', val=addr, size=size, filename=f'/proc/self/fd/{fd}')
    data = os.pread(fd, size, 0)
    require(len(data) == os.fstat(fd).st_size == size, 'short CPU observation')
    return data


def _landing(low, image):
    # EfiEntry.smArm copies smBegin through apDead's terminal jump. Use
    # the checked adapter's own length, worker displacement and idle loop.
    rx = image[1024:1024+efi.RAW_SIZE]
    require(efi.digest(rx) == efi.ADAPTER, 'wrong CPU adapter')
    size, = struct.unpack_from('<I', rx, 0x32d)
    original = rx[0x378:]
    idle = bytes.fromhex('fb f4 fa 48 83 3f 01 75 f7')  # sti; hlt; cli; cmpq $1,(%rdi); jne apIdle
    require(len(original) == size <= 4096 and original.endswith(b'\xf4\xeb\xfd') and
            original.count(idle) == 1, 'wrong AP monitor layout')
    offsets = [i for i in range(0, len(low), 4096) if low.startswith(original[:40], i)]
    require(len(offsets) == 1, 'missing or duplicate SIPI page')
    off, = offsets
    vector = 0x10000 + off
    actual = low[off:off+size]
    base, target = struct.unpack_from('<I4xQ', actual, 0x130)
    worker = 0x36b + struct.unpack_from('<i', rx, 0x367)[0]
    text = target - worker
    edge = text + efi.DATA_RVA - 4096
    require(0x400000 <= base <= (2560 - 1024) << 20 and not base % 4096 and
            efi.RAW_SIZE <= worker < efi.RX_SIZE and 0x400000 <= text < edge <= 2560 << 20 and
            not text % 4096 and (edge <= base or text >= base + (1 << 30)), 'invalid AP relocation')
    fixed = bytearray(original)
    for at, n in ((0x28, 0x2e), (0x6a, 0x70), (0x12a, 0x108)):
        struct.pack_into('<I', fixed, at, vector+n)
    struct.pack_into('<I', fixed, 0x130, base)
    struct.pack_into('<Q', fixed, 0x138, target)
    require(fixed == actual, 'unexpected change to startup page')
    return vector, base, text, edge, _HIGH + original.index(idle) + 2


def _launch(m, image, count, xps):
    require(type(count) is int and 1 <= count <= 16, 'invalid processor count')
    vector, base, text, edge, idle = _landing(_memory(m, 0x10000, 0x90000), image)
    record = _memory(m, base + 0x40000, 0x2400)
    roster = struct.unpack_from(f'<{count}I', record)
    expected = (0, 1, 2, 4, 5, 6) if count == 6 else tuple(range(count))
    if xps:
        expected = ap_threads.XPS_IDS
        require(max(base + (1 << 30), edge) <= ap_threads.XPS_LOW_MIB << 20,
                'XPS fixture escaped low memory')
    require(roster[0] == 0 and tuple(sorted(roster)) == expected, 'wrong AP identities')
    package = efi.DATA_FILE + 8
    wire, extent = struct.unpack_from('<QQ', image, package)
    require(110 <= wire <= 0x1ffff000 and extent == wire + 0x300058 and
            package + extent <= len(image), 'invalid packed extent')
    tag, length = struct.unpack_from('<8sQ', image, package + 0x300058)
    require(tag == b'FRMZCP01' and 110 <= length <= 0x1ffff000, 'invalid expanded archive length')
    end = base + 0x111000 + length
    start = (end - base + 0xfffff) >> 20  # EfiSweep rounds relative to the arena
    header = struct.unpack_from('<9Q', record, 4096)
    require(header[1] in _MODES and header == (
        vector, header[1], count, base + (start << 20), text, edge, 1, 0x32504d534d524f46, end),
        'incomplete or stale launch')
    blocks = []
    for i, cpu in enumerate(roster):
        n = len(range(start+i, 1024, count))
        require(n > 0 and struct.unpack_from('<8Q', record, 8192 + 64*i) == (3, cpu, n, 0, 0, 0, 0, 0),
                'stripe did not complete on its assigned processor')
        blocks.append(n)
    shadows = {cpu: base + 0x60000 + 0x6000*j for j, cpu in enumerate(roster[1:])}
    return dict(base=base, apic=list(roster), mode=_MODES[header[1]], cleared_mib=blocks,
                archive_end=end, idle_rip=idle, shadows=shadows)


def _idle(m, index, park, idle):
    sample = m.cmd('human-monitor-command', **{'command-line': 'info registers', 'cpu-index': index})
    fields = re.findall(r'\b(RDI|RSP|RIP|RFL|CPL|HLT|CR0|CR3|CR4|EFER)=([0-9a-fA-F]+)\b', sample)
    regs = {key: int(value, 16) for key, value in fields}
    require(len(fields) == len(regs) == 10 and
            re.findall(r'^CPU#(\d+)\r?$', sample, re.M) == [str(index)], 'incomplete AP register report')
    require(regs['CPL'] == 0 and regs['CR3'] == park and regs['CR4'] == 0x630 and
            regs['EFER'] & 0xd01 == 0xd01 and regs['CR0'] & 0x8001000d == 0x80010001,
            f'wrong AP park root or execution mode on CPU {index}')
    if regs['HLT'] == 0 and _HIGH <= regs['RIP'] < _HIGH + 4096:
        return False  # timer interrupt or bounded apWarm after completion
    require(regs['HLT'] == 1 and regs['RIP'] == idle and regs['RFL'] & 0x200 and
            regs['RSP'] == _HIGH + 0x5000 and regs['RDI'] == _HIGH + 0x2000,
            f'wrong AP monitor idle state on CPU {index}')
    return True


def _peers(m, boot):
    roster = boot['apic']
    count = len(roster)
    cpus = m.cmd('query-cpus-fast')
    require(len(cpus) == count == len({row['thread-id'] for row in cpus}), 'incomplete processor set')
    indices = {m.cmd('qom-get', path=c['qom-path'], property='apic-id'): c['cpu-index'] for c in cpus}
    require(set(indices) == set(roster) and indices[0] == 0, 'unexpected APIC topology')
    ap_threads.check_indices(indices)
    # Twin.twinStart assigns lanes in MADT order, not QEMU or APIC order.
    pages = _memory(m, 0x2f9000, 8192*(count-1)) if count > 1 else b''
    counters = {}
    for j, cpu in enumerate(roster[1:]):
        p = 8192*j
        park = boot['base'] + 0x100000 + 4096*j
        state, = struct.unpack_from('<Q', pages, p)
        mode, = struct.unpack_from('<Q', pages, p+72)
        require(_MODES.get(mode << 8) == boot['mode'] and struct.unpack_from('<5Q', pages, p+96) == (
            park, boot['shadows'][cpu], boot['archive_end'], boot['base'] + (1 << 30), cpu),
            f'wrong AP monitor identity or roots for APIC {cpu}')
        if state in (1, 3):  # smDoor request or completion not yet joined
            return None
        require(state == 2, f'APIC {cpu} not ready')
        started, done, ticks = struct.unpack_from('<3Q', pages, p+40)
        syscalls, faults, slices = struct.unpack_from('<3Q', pages, p+136)
        require(started == done == syscalls + faults + slices and ticks > slices,
                f'inconsistent AP counters for APIC {cpu}')
        if not _idle(m, indices[cpu], park, boot['idle_rip']):
            return None
        counters[cpu] = dict(started=started, done=done, ticks=ticks,
                             syscalls=syscalls, faults=faults, slices=slices)
    return counters


def _capture(m, *, image=None, count=None, boot=None, xps=False):
    # apEndAck increments +56 only after the vector-32 EOI. Require a fresh
    # interrupt on every AP, including at startup without an ap-threads run.
    before = boot['counters'] if boot is not None else None
    for attempt in range(16):
        if attempt:
            time.sleep((.003, .005, .009)[attempt % 3])
        m.cmd('stop')
        try:
            require(m.cmd('query-status').get('running') is False, 'guest did not stop')
            if boot is None:
                boot = _launch(m, image, count, xps)
            now = _peers(m, boot)
            if now is None:
                continue
            if before is None:
                before = now
            if all(now[cpu]['ticks'] > before[cpu]['ticks'] for cpu in now):
                return dict(boot, counters=now)
        finally:
            m.cmd('cont')
    raise ValueError('missing joined AP idle snapshot or timer progress')


def observe(m, image, count, *, xps=False):
    """Check the launch and each live AP monitor at the ready shell."""
    return _capture(m, image=image, count=count, xps=xps)


def activity(m, boot):
    """After ap-threads completes, require new joined work on each AP.

    These are monitor totals, not per-task attribution. The separate
    ap_threads observer checks the tagged CPL3 jobs and live shadow CR3s.
    """
    after = _capture(m, boot=boot)['counters']
    deltas = {}
    for cpu, counters in after.items():
        delta = {k: v - boot['counters'][cpu][k] for k, v in counters.items()}
        require(min(delta.values()) >= 0 and delta['done'] > 0 and delta['ticks'] >= delta['slices'],
                f'missing or inconsistent AP work for APIC {cpu}')
        deltas[cpu] = delta
    return deltas
