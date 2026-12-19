#!/usr/bin/env python3
"""Read-only XPS evidence for native Form. Never accesses physical memory."""
import ctypes as c
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess as sp
import tempfile

from native import HERE, INVALID, U64, host, require

ROOT = HERE.parents[1]
KERNEL = HERE.parent / 'kernel'
FORM = ROOT / 'form'
CPU = Path('/sys/devices/system/cpu')
CPUS = set(range(16))
DEVICES = '543acdd257dcd79c3319eb11a2f3699374b20285036247398d8c9c1cb8d40434 Device'
TAGS = ('host display thermal media portA portB portC portD aux accelerator usbA serial link '
        'usbB radio wireless controlA controlB bus chipset storage').split()
HARDWARE = '69bfaee9f39e9ef6e64046e603e6639fc1ceea88462f932d18ab5bb57f2a57b6 XpsQuery XpsWalk'


def run(d, *cmd):
    p = sp.run(cmd, cwd=d, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=90)
    if p.returncode:
        raise RuntimeError(f'{cmd[0]} failed: {p.stdout[-1024:].decode(errors="replace")}')
    return p.stdout


def shared(d, stem, directory=KERNEL, profile=HARDWARE):
    legacy = ((profile == HARDWARE and stem in {'XpsQuery', 'XpsWalk'}) or
              (profile == DEVICES and stem == 'Device'))
    options = ['--unverified'] if legacy else []
    run(d, FORM, '--assembly', *options, '--architecture', profile, directory / (stem + '.form'), stem + '.s')
    run(d, 'cc', '-shared', '-nostdlib', '-Wl,-z,defs,-Bsymbolic,-z,noexecstack',
        '-o', stem + '.so', stem + '.s')
    return c.CDLL(str(d / (stem + '.so')))


def word(lib, name, arity=1):
    f = getattr(lib, name)
    f.restype, f.argtypes = U64, [U64] * arity
    return f


def cpuset(value):
    result = set()
    for block in value.strip().split(','):
        lo, *hi = (int(n) for n in block.split('-'))
        require(len(hi) <= 1 and lo <= (hi or [lo])[0] < 16, 'unknown CPU range')
        result.update(range(lo, (hi or [lo])[0] + 1))
    return result


def check_cache(lib, cpu, index, raw, apics):
    a, b, last, _ = raw
    level, kind = word(lib, 'xpsLevel')(a), word(lib, 'xpsKind')(a)
    ways, parts, line = (word(lib, 'xps' + name)(b) + 1 for name in ('Ways', 'Parts', 'Line'))
    sharing = word(lib, 'xpsSharing')(a) + 1
    require((kind, level, sharing) == (a & 31, (a >> 5) & 7, ((a >> 14) & 4095) + 1),
            'CPUID cache attributes')
    require(word(lib, 'xpsGeometry')(b) == b and line == 64 and parts == 1,
            'CPUID cache geometry')
    # This machine uses only powers of two for the addressable ID span.
    # Only *observed* IDs count as siblings. Holes in the space are normal.
    require(sharing in (1, 2, 8, 64), 'unmodeled APIC ID span')
    group = {n for n, key in apics.items() if key // sharing == apics[cpu] // sharing}
    if level in (2, 3):
        slot = word(lib, f'xpsL{level}Id')
        require(sharing == (8 if level == 2 else 64) and
                {n for n, key in apics.items() if slot(key) == slot(apics[cpu])} == group,
                'APIC quotient mismatch')
    folder = CPU / f'cpu{cpu}/cache/index{index}'
    def attr(name):
        return (folder / name).read_text().strip()
    size = ways * parts * line * (last + 1)
    require((level, {1: 'Data', 2: 'Instruction', 3: 'Unified'}[kind], line, ways, parts, last + 1,
             f'{size // 1024}K', group) ==
            (int(attr('level')), attr('type'), int(attr('coherency_line_size')),
             int(attr('ways_of_associativity')), int(attr('physical_line_partition')),
             int(attr('number_of_sets')), attr('size'), cpuset(attr('shared_cpu_list'))),
            f'CPUID and Linux disagree on CPU {cpu} cache {index}')
    return level, tuple(sorted(group))


def vector_cases(d, lib):
    # The four rows are the reflected ISA subject of the four affine proofs.
    run(d, FORM, '--kind', 'form', HERE / 'Lanes.form', 'lanes.bin')
    rows = list(struct.iter_unpack('<4Q', (d / 'lanes.bin').read_bytes()))
    require(rows == [(1, i + 8, i, i + 4) for i in range(4)], 'unexpected scalar lane program')
    code = c.string_at(lib.xpsAdd, 20)
    require(code == bytes.fromhex('c5fe6f0f c5fe6f16 c5f5d4c2 c5fe7f02 c5f877 c3'),
            'unexpected loaded vector witness')
    insn = int.from_bytes(code[8:12], 'little')
    require([word(lib, 'xpsAdd' + name)(insn) for name in ('Dest', 'Left', 'Right')] == [0, 1, 2],
            'wrong VPADDQ operands')
    rng = random.Random(388)
    samples = [(0, 1, INVALID, 1 << 63, INVALID, INVALID, 1, 1 << 63)]
    samples.extend(tuple(rng.getrandbits(64) for _ in range(8)) for _ in range(31))
    cases = []
    for sample in samples:
        regs = [*sample, 0, 0, 0, 0]
        for _, dst, x, y in rows:
            regs[dst] = (regs[x] + regs[y]) & INVALID
        cases.append(((U64 * 4)(*sample[:4]), (U64 * 4)(*sample[4:]), regs[8:]))
    return cases


def exercise(d, lib):
    lib.xpsCpuid.restype, lib.xpsCpuid.argtypes = None, [c.c_uint32, c.c_uint32, c.POINTER(c.c_uint32)]
    lib.xpsAdd.restype, lib.xpsAdd.argtypes = None, [c.POINTER(U64)] * 3
    read_state = word(lib, 'xpsState', 0)
    vector, allowed = word(lib, 'xpsVector', 4), word(lib, 'xpsCanAdd', 4)
    out = (U64 * 4)()
    buf = (c.c_uint32 * 4)()
    def leaf(index, sub=0):
        lib.xpsCpuid(index, sub, buf)
        return tuple(buf)
    # No vector operations on synthetic capabilities. Exercise every combination.
    bits = [(0, 26), (1, 26), (1, 27), (1, 28), (2, 5), (3, 1), (3, 2)]
    for key in range(128):
        args = [INVALID] * 4
        for i, (j, k) in enumerate(bits):
            if not key & (1 << i):
                args[j] ^= 1 << k
        require(vector(*args) == key and allowed(*args) == int(key == 127), 'feature refusal mismatch')
    cases = vector_cases(d, lib)
    cores, caches, apics = [], {}, {}
    original = os.sched_getaffinity(0)
    require(original == CPUS, 'need access to all 16 logical CPUs')
    try:
        for cpu in sorted(CPUS):
            os.sched_setaffinity(0, {cpu})
            top, b, c0, d0 = leaf(0)
            require(os.sched_getaffinity(0) == {cpu} and top >= 31 and
                    struct.pack('<III', b, d0, c0) == b'GenuineIntel' and
                    leaf(0x80000000)[0] >= 0x80000008, 'unsupported CPUID profile')
            sig, _, ecx, edx = leaf(1)
            ext = leaf(7)[1]
            xcr = read_state()
            widths = leaf(0x80000008)[0]
            require(sig == 0xc06c2 and leaf(26)[0] >> 24 == (0x40 if cpu < 4 else 0x20) and
                    (word(lib, 'xpsPhysical')(widths), word(lib, 'xpsLinear')(widths)) == (46, 48),
                    'unexpected processor identity or address width')
            require(leaf(31)[1] and leaf(31)[2] >> 8 & 255 == 1, 'no thread topology level')
            apics[cpu] = leaf(31)[3]
            require(leaf(0x80000001)[3] & (1 << 20), 'no NX capability')
            args = edx, ecx, ext, xcr
            require(all(args[j] & (1 << k) for j, k in bits) and allowed(*args) == 1,
                    'AVX2 or OS context unavailable')
            cores.append((sig, widths, *args))
            entries = list(itertools.takewhile(lambda row: row[0] & 31, (leaf(4, i) for i in range(8))))
            require(len(entries) == (4 if cpu < 12 else 3) ==
                    len(list((CPU / f'cpu{cpu}/cache').glob('index*'))), 'unexpected cache depth')
            caches[cpu] = entries
            for left, right, expected in cases:
                lib.xpsAdd(left, right, out)
                require(list(out) == expected, f'VPADDQ mismatch on CPU {cpu}')
            require(leaf(31)[3] == apics[cpu] and os.sched_getaffinity(0) == {cpu}, 'CPU changed')
    finally:
        os.sched_setaffinity(0, original)
    require(len(set(apics.values())) == 16, 'repeated x2APIC ID')
    groups = {check_cache(lib, cpu, i, entry, apics)
              for cpu, entries in caches.items() for i, entry in enumerate(entries)}
    require({g for l, g in groups if l == 2} ==
            {(0,), (1,), (2,), (3,), tuple(range(4, 8)), tuple(range(8, 12)), tuple(range(12, 16))}
            and {g for l, g in groups if l == 3} == {tuple(range(12))}, 'cache-sharing profile changed')
    return cores, apics, caches, len(cores) * len(cases)


def cpu_evidence(cores, apics, caches):
    # Generate proof *applications* only. No observations become axioms.
    lines = ['import XpsCpu']
    for cpu, values in enumerate(cores):
        raw = ' '.join(map(hex, values))
        lines += [f'theorem core{cpu} : XpsCore {raw} :=',
                  f'  xpsCoreObserved {raw} (wSelf 0xc06c2) (wSelf 0x2e) (wSelf 0x30) (wSelf 0x7f)']
        # Linux CPUs 12..15 start at x2APIC 0x40, not 0x30. Two ID
        # blocks are unpopulated. Renumbering the groups loses that fact.
        l2 = cpu if cpu < 4 else (4, 5, 8)[cpu // 4 - 1]
        lines.append(f'theorem ltwo{cpu} : WSame (xpsL2Id {apics[cpu]:#x}) {l2:#x} := by rfl')
        if cpu < 12:
            lines.append(f'theorem lthree{cpu} : WSame (xpsL3Id {apics[cpu]:#x}) 0x0 := by rfl')
    # Check the raw projected fields once per distinct leaf, not per cache hit.
    leaves = sorted({(a, b) for entries in caches.values() for a, b, _, _ in entries})
    for i, (a, b) in enumerate(leaves):
        for field, inp, val in [('Kind', a, a & 31), ('Level', a, (a >> 5) & 7),
                                ('Sharing', a, (a >> 14) & 4095), ('Line', b, 63),
                                ('Parts', b, 0), ('Ways', b, b >> 22)]:
            lines.append(f'theorem observed{field}{i} : WSame (xps{field} {inp:#x}) {val:#x} := by rfl')
    return '\n'.join(lines) + '\n'


def attest(d, cores, apics, caches):
    for src in ('Words.form', 'XpsCpu.form'):
        shutil.copyfile(KERNEL / src, d / src)
    path = d / 'Measured.form'
    path.write_text(cpu_evidence(cores, apics, caches))
    run(d, FORM, '--check', path)
    # Change the arguments, not the specification. Never send fabricated
    # state to xpsAdd. The missing APIC blocks must not be filled in.
    controls = []
    for field, value in [(0, cores[0][0] ^ 1), (1, (cores[0][1] & ~255) | 52), (5, cores[0][5] & ~4)]:
        changed = list(cores[0])
        changed[field] = value
        controls.append(([tuple(changed), *cores[1:]], apics, 'core0'))
    controls.append((cores, {**apics, 12: 0x30}, 'ltwo12'))
    bad = d / 'WrongCpu.form'
    for cpus, ids, declaration in controls:
        bad.write_text(cpu_evidence(cpus, ids, caches))
        p = sp.run([FORM, '--check', bad], cwd=d, capture_output=True, timeout=30)
        expected = f'declaration {declaration} failed type checking'.encode()
        require(p.returncode == 1 and expected in p.stderr.splitlines(),
                'changed CPU evidence was not rejected at ' + declaration)
    return len(controls)


def cpu_check(d):
    machine = host()
    lib = shared(d, 'XpsQuery')
    cores, apics, caches, calls = exercise(d, lib)
    refused = attest(d, cores, apics, caches)
    require(host() == machine, 'machine changed during observation')
    return dict(logical_cpus=len(cores), physical_bits=46, linear_bits=48,
                cpuid_cache_rows=sum(map(len, caches.values())), l2_groups=7,
                feature_keys=128, vpaddq_calls=calls, form_attested=True, altered_reports_rejected=refused)


def translation_check(d):
    # Private synthetic page tables, not actual CR3, mappings or MMIO.
    lib = shared(d, 'XpsWalk')
    publish, walk = word(lib, 'xpsPublish', 2), word(lib, 'xpsWalk', 3)
    repair = word(lib, 'xpsRebuild')
    tables = (U64 * (512 * 4))()
    arena = c.addressof(tables)
    top = (1 << 46) - 4096
    offsets = [word(lib, f'xps{level}Slot') for level in ('Root', 'Pdpt', 'Pd', 'Pt')]
    shifts = (39, 30, 21, 12)
    for shift, slot in zip(shifts, offsets):
        for index in range(512):
            va = index << shift
            require(slot(va) == index * 8 and repair(va) == va, 'page index mismatch')
    for bad in [1, 4095, 4097, 1 << 46, 1 << 51, 1 << 63, INVALID]:
        require(publish(bad, 1) == INVALID, 'accepted out-of-range or unaligned frame')
    for bad in [6, 7, 8, 64, 1 << 32, INVALID]:
        require(publish(4096, bad) == INVALID, 'accepted invalid permission')
    calls = 0
    def expect(va, op, pa):
        nonlocal calls
        require(walk(arena, va, op) == pa, 'unexpected page result')
        calls += 1
    for va in [0, 4095, 4096, 0x123456789abc, (1 << 47) - 1]:
        indices = [i * 512 + ((va >> shift) & 511) for i, shift in enumerate(shifts)]
        for i, idx in enumerate(indices[:3], 1):
            tables[idx] = i * 4096 + 7
        leaf = indices[3]
        for frame in (0, 0x100000, top):
            for key in range(6):
                flags = 4 | (key << 9) | (key & 2) | int(key != 0) | (0 if key & 4 else 1 << 63)
                tables[leaf] = publish(frame, key)
                require(tables[leaf] == frame | flags, 'wrong kernel entry')
                for op in (0, 1, 2, 3, 4, 8, INVALID):
                    ok = key and op in (1, 2, 4) and (key | 1) & op
                    expect(va, op, frame + va % 4096 if ok else INVALID)
        for idx in indices[:3]:
            saved = tables[idx]
            for bad in (0, saved | 128, saved ^ 2, saved ^ 4, INVALID):
                tables[idx] = bad
                expect(va, 1, INVALID)
            tables[idx] = saved
        for bad in (0, 1, 4, 7, INVALID, *(5 | (1 << n) for n in range(46, 52))):
            tables[leaf] = bad
            expect(va, 1, INVALID)
        tables[leaf] = publish(top, 5)
        before = bytes(tables)
        for offset in range(4096):
            expect((va & ~4095) | offset, 4, top | offset)
        for high in (1 << 47, 1 << 48, 1 << 63):
            expect(va | high, 1, INVALID)
        require(bytes(tables) == before, 'walk mutated its input')
        for idx in indices:
            tables[idx] = 0
        expect(va, 1, INVALID)
    return dict(slot_tests=4 * 512, private_walks=calls, active_tables=False)


# Stable, non-identifying inventory format from check-service-platform.py.
# Resolve group membership by device name, not ephemeral group numbers.
def pci_snapshot():
    reference = json.loads((ROOT / 'config/service-platform-v1.json').read_text())['reference']
    paths = sorted(Path('/sys/bus/pci/devices').iterdir())
    rank = {dev.name: i for i, dev in enumerate(paths)}
    rows, peers = [], []
    for dev in paths:
        fields = [(dev / k).read_text().strip() for k in ('class', 'vendor', 'device', 'revision')]
        group = sorted(q.name for q in (dev / 'iommu_group/devices').iterdir())
        require(dev.name in group and all(k in rank for k in group), 'incomplete PCI group')
        peers.append(tuple(rank[k] for k in group))
        rows.append([dev.name, *fields, group])
    digest = hashlib.sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest()
    units = len(list(Path('/sys/class/iommu').iterdir()))
    require((digest, len(paths), len(set(peers)), units) ==
            tuple(reference[k] for k in ('pci_sha256', 'pci_devices', 'pci_groups', 'iommu_units')),
            'PCI/IOMMU reference changed; do not infer ownership from stale ranks')
    require(all(peers[j] == group for group in peers for j in group), 'inconsistent PCI partition')
    return peers, units


def attest_devices(d, peers):
    # Every dispatch label is distinct by construction. Use the group order
    # of the actual PCI census, not the declaration's key lists. Do not
    # interpolate device strings, BDFs or paths into generated source.
    groups = sorted(set(peers))
    require(len(groups) == len(TAGS), 'unexpected number of domains')
    for stem in ('Groups', 'Isolation'):
        shutil.copyfile(HERE / (stem + '.form'), d / (stem + '.form'))
    lines = ['import Isolation']
    for i, group in enumerate(peers):
        name = TAGS[groups.index(group)]
        lines.append(f'theorem domain{i} : Domain_At Domain_K{i} {i} Domain_{name} := Domain_Here Domain_K{i}')
        lines.append(f'theorem live{i} : DLive (Domain Domain_K{i}) := '
                     f'@dKnownLive Domain_{name} (fun (v : DFalse) => v)')
    path = d / 'Devices.form'
    path.write_text('\n'.join(lines) + '\n')
    run(d, FORM, '--check', path)
    # Change only a type: split 10 from its actual peers. Check that the
    # exact theorem fails even though this is a recognized, live domain.
    path.write_text(path.read_text().replace('Domain_K10 10 Domain_usbA', 'Domain_K10 10 Domain_usbB'))
    p = sp.run([FORM, '--check', path], cwd=d, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=30)
    require(p.returncode == 1 and b'declaration domain10 failed type checking' in p.stdout,
            'changed group proof was not rejected')


def device_check(d):
    peers, units = pci_snapshot()
    attest_devices(d, peers)
    lib = shared(d, 'Device', HERE, DEVICES)
    domain, same = word(lib, 'Domain'), word(lib, 'sameGroup', 2)
    groups = sorted(set(peers))
    require([domain(i) for i in range(len(peers))] == [groups.index(g) + 1 for g in peers],
            'different native device ranks')
    for i, group in enumerate(peers):
        for j in range(len(peers)):
            require(same(i, j) == int(j in group), 'different native PCI partition')
    for key in itertools.chain(range(len(peers), 513), (1 << 32, 1 << 63, INVALID)):
        require(domain(key) == same(key, key) == same(0, key) == same(key, 0) == 0,
                'unknown device received a group')
    require(pci_snapshot() == (peers, units), 'device grouping changed during check')
    return dict(architecture=DEVICES, functions=len(peers), groups=len(groups), iommu_units=units,
                shared_groups=sum(len(g) > 1 for g in groups), ordered_pairs=len(peers)**2,
                mediation_verified=False, device_access=False)


def check(d):
    return dict(architecture=HARDWARE, cpu=cpu_check(d), paging=translation_check(d), devices=device_check(d))


def main():
    with tempfile.TemporaryDirectory(prefix='xps-hardware-', dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        print(json.dumps(check(Path(tmp).resolve()), indent=2))


if __name__ == '__main__':
    main()
