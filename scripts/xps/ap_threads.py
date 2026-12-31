"""Build and observe an untrusted, guest-only x86-64 RAM shell regression."""
from pathlib import Path
import re
import struct
import tempfile
import time

if __package__:
    from .guest_build import run
else:
    from guest_build import run


_LOOP = 0x500000
_LOOP_BYTES = 0x59
# CPUID.1:EBX[31:24] and CPUID.1F:EDX on the reference DA14260. These
# are physical APIC identities, not Linux processor numbers or affinities.
XPS_IDS = (0, 8, 16, 24, 32, 34, 36, 38, 40, 42, 44, 46, 64, 66, 68, 70)
XPS_LOW_MIB = 1632  # rounded Linux span from 1 MiB, not usable EFI memory
_TAG = 0x4150544800000000
_JOBS = 20
_SUM = sum(i * (1 + 3072 * 32768) for i in range(1, _JOBS + 1))
_REGS = re.compile(r'\b(RDI|RSI|RSP|RIP|RFL|CPL|HLT|CR3)=([0-9a-fA-F]+)\b')


def _layout(elf):
    # Require a fixed-address executable, a real unmapped #PF test gap and
    # a dedicated RX load for the loop, not a guessed RIP in arbitrary text.
    if (len(elf) > 32768 or elf[:7] != b'\x7fELF\x02\x01\x01' or
            struct.unpack_from('<HH', elf, 16) != (2, 62)):
        raise ValueError('bad AP test ELF')
    table, = struct.unpack_from('<Q', elf, 32)
    stride, count = struct.unpack_from('<HH', elf, 54)
    if stride != 56 or table + stride * count > len(elf):
        raise ValueError('bad AP test program headers')
    loops = 0
    for i in range(count):
        tag, flags, off, va, _, size, mem, _ = struct.unpack_from('<II6Q', elf, table + i * stride)
        if tag in (2, 3) or (tag == 1 and (flags & 3 == 3 or size > mem or off + size > len(elf))):
            raise ValueError('not a static W^X fixture')
        if tag == 1 and va < 0x480000 + _JOBS * 4096 and va + mem > 0x480000:
            raise ValueError('occupied AP test gap')
        if tag == 1 and va == _LOOP and flags == 5 and size == mem == _LOOP_BYTES:
            loops += 1
    if loops != 1:
        raise ValueError('missing AP test loop')


def files(work: Path) -> dict[str, bytes]:
    """Only return guest archive bytes. Never run the fixture on the host."""
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp).resolve()
        exe = d / 'ap-threads'
        run(d, 'gcc', '-std=gnu11', '-Os', '-Wall', '-Wextra', '-Werror',
            '-ffreestanding', '-mgeneral-regs-only', '-mno-red-zone', '-fno-stack-protector',
            '-fno-asynchronous-unwind-tables', '-fcf-protection=none', '-fno-pie',
            '-no-pie', '-nostdlib', '-static', '-s',
            f'-Wl,-z,noexecstack,--build-id=none,--section-start=.aploop={_LOOP:#x}',
            '-o', exe, Path(__file__).resolve().with_suffix('.c'))
        exe.chmod(0o600)
        elf = exe.read_bytes()
        _layout(elf)
        return {'/usr/bin/ap-threads': elf}


def _mask(apic):
    ids = tuple(apic)
    if (len(ids) > 16 or any(type(i) is not int or not 0 <= i < 128 for i in ids) or
            len(ids) != len(set(ids)) or 0 not in ids):
        raise ValueError('expected at most 16 distinct 7-bit APIC IDs including the BSP')
    mask = sum(1 << i for i in ids)
    return f'{mask:032x}' if mask > 0xffff else f'{mask:04x}'


def command(apic):
    return 'ap-threads ' + _mask(apic)


def expected(apic):
    mask = _mask(apic)
    space = '\n' if len(mask) == 32 else ' '
    return f'ap-threads ok apic={mask} sum={_SUM:016x}{space}tls fp trap tick pages'


def mismatch(apic):
    """Request the wrong roster, but still a syntactically valid mask."""
    actual = _mask(apic)
    other = int(actual, 16) ^ 2
    return f'ap-threads {other:0{len(actual)}x}; echo status=$?', 'ap-threads FAIL apic=' + actual


def check_indices(indices):
    _mask(indices)
    # With the sparse XPS slots QEMU also leaves gaps in CPU indices.
    # Other runs use a dense set of indices even when APIC IDs are sparse.
    xps = tuple(sorted(indices)) == XPS_IDS
    if (any(type(i) is not int for i in indices.values()) or indices[0] != 0 or
            (any(k != i for k, i in indices.items()) if xps else
             set(indices.values()) != set(range(len(indices))))):
        raise ValueError('incomplete AP CPU index map')


def sample(m, indices):
    """One stopped QMP snapshot. indices maps APIC ID to QEMU CPU index.

    The caller owns stop/cont. Return only tagged CPL3 loop hits, never a
    count inferred from topology, guest affinity or a monitor idle state.
    """
    check_indices(indices)
    if m.cmd('query-status').get('running') is not False:
        raise ValueError('AP sample requires a stopped guest')
    hits = {}
    for apic, index in indices.items():
        text = m.cmd('human-monitor-command', **{'command-line': 'info registers', 'cpu-index': index})
        fields = _REGS.findall(text)
        regs = {name: int(value, 16) for name, value in fields}
        if (len(fields) != 8 or len(regs) != 8 or
                re.findall(r'^CPU#([0-9]+)\r?$', text, re.M) != [str(index)]):
            raise ValueError('incomplete AP register report')
        job = regs['RDI'] - _TAG
        if not (_LOOP <= regs['RIP'] < _LOOP + _LOOP_BYTES and 0 <= job < _JOBS):
            continue
        if not (regs['RSI'] == job + 1 and regs['CPL'] == 3 and regs['HLT'] == 0 and
                regs['RFL'] & 0x200 and 0x400000 <= regs['RSP'] < 1 << 47 and
                0 < regs['CR3'] < 2560 << 20 and not regs['CR3'] % 4096):
            raise ValueError('bad live AP user state')
        hits[apic] = regs
    # Shared user pages, but distinct simultaneous workers, stacks and
    # per-AP shadow roots on the native EFI route (not the Peer KVM route).
    for name in ('RDI', 'RSP', 'CR3'):
        if len({r[name] for r in hits.values()}) != len(hits):
            raise ValueError('aliased AP ' + name)
    return hits


def observe(m, apic, *, shadows=None):
    """Call after typing command(apic). Independently check exact QOM IDs.

    Keep one same-stop BSP+AP witness per AP, not a claim that the entire
    roster was running at the same instant. No guest memory writes, CPU
    selection changes or monitor pokes. Always resume before returning.
    """
    ids = tuple(apic)
    _mask(ids)
    rows = m.cmd('query-cpus-fast')
    indices = {m.cmd('qom-get', path=c['qom-path'], property='apic-id'): c['cpu-index'] for c in rows}
    if len(rows) != len(ids) or set(indices) != set(ids):
        raise ValueError('QMP APIC identities changed')
    if shadows is not None and set(shadows) != set(ids) - {0}:
        raise ValueError('wrong AP shadow set')
    frames, roots = [], {}
    # Yield longer while the 20 siblings clone and cross the page barriers.
    # Once any tagged CPU appears, sample densely during the short user
    # phase. The stop budget and wall deadline are unchanged.
    started = False
    deadline = time.monotonic() + 10
    for attempt in range(256):
        if time.monotonic() >= deadline:
            break
        m.cmd('stop')
        try:
            live = sample(m, indices)
        finally:
            m.cmd('cont')
        if 0 in live and (len(live) > 1 or len(ids) == 1):
            if live.keys() - roots.keys():
                frames.append(live)
            for cpu, regs in live.items():
                root = regs['CR3']
                if (roots.setdefault(cpu, root) != root or
                        (cpu and shadows is not None and shadows[cpu] != root)):
                    raise ValueError('wrong AP user root')
            if len(set(roots.values())) != len(roots):
                raise ValueError('aliased AP user roots')
            if len(roots) == len(ids):
                return dict(stops=attempt + 1, frames=frames)
        # Vary the phase against periodic guest interrupts. Do not hold a
        # CPU or require a simultaneous all-core rendezvous for this test.
        if live:
            started = True
        delays = (.0017, .0045, .0072, .0032, .0051, .0025, .0083) if started else (.014, .018, .021, .025)
        time.sleep(delays[attempt % len(delays)])
    raise ValueError(f'missing simultaneous BSP/user samples for APIC IDs {sorted(set(ids) - roots.keys())}')
