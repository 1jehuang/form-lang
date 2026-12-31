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

if __package__:
    from .ap_threads import XPS_IDS, XPS_LOW_MIB
    from .native import HERE, INVALID, U64, host, host_rows, rejected_at, require
else:
    from ap_threads import XPS_IDS, XPS_LOW_MIB
    from native import HERE, INVALID, U64, host, host_rows, rejected_at, require

ROOT = HERE.parents[1]
KERNEL = HERE.parent / 'kernel'
FORM = ROOT / 'form'
CPU = Path('/sys/devices/system/cpu')
CPUS = set(range(16))
DEVICES = ('2:423be14273ca84f338df2ab7696ad25a57c9ac0379ec6380bbd93a27e636cba2:'
           '4350d9d7609c5180e785901ae48b54638f8fc0ed694f819609353808e2769899 Device')
TAGS = ('host display thermal media portA portB portC portD aux accelerator usbA serial link '
        'usbB radio wireless controlA controlB bus chipset storage').split()
HARDWARE = ('2:f4a95bc8d495807f305a913f12712dc3c42cefa33631f280b58a0d26edc604d1:'
            '633ac6c069e2cc5a7f595a6058b9cd7b7bbd67a194d524405a107222ad98485a XpsRaw XpsQuery XpsWalk')
# The assembly inputs and the entire relocation-free object are separate
# admissions. Never load whatever the toolchain happens to have produced.
ASSEMBLY = {
    'chip/XpsRaw.s': '4986a788d67c41e42e6ec7cd007f5ac2f3b6247c44ecd259e6dcbb5c7283714e',
    'chip/XpsQuery.s': '3c214cbd9a9278103dccbdac802152f948eaf6cb4cd823e82688543b6154fd56',
    'chip/XpsWalk.s': '44a8d7a36c1b526b43d3c1645345813dfc6a6b7f58088e95ea5c50b809e3061a',
    'group/Device.s': '7e06b0cb030bf08138c66b3564c16a6a2771ab59601137f5cf0e22fa115ffb9a',
}
NATIVE = '498b95515dea43d9109bd10818b6bdd95499704ce4f080079a5e73723891da98'
# Bind the comparison to the whole reviewed test loader, including the
# post-scrub AP monitor. Only the CPUID decision is exercised here.
EFI_ENTRY = 'b6e08ac62a7853a9e17a5631d597af9cf953e25acf6987ad35d021df63e4b299'
TCG = struct.unpack('<III', b'TCGTCGTCGTCG')


def environment(d):
    return dict(LC_ALL='C', HOME=str(d), TMPDIR=str(d), PATH='/usr/bin:/bin')


def run(d, *cmd):
    p = sp.run(cmd, cwd=d, env=environment(d), stdout=sp.PIPE, stderr=sp.STDOUT, timeout=240)
    if p.returncode:
        raise RuntimeError(f'{cmd[0]} failed: {p.stdout[-1024:].decode(errors="replace")}')
    return p.stdout


def verified(path, expected):
    require(not path.is_symlink() and path.is_file() and
            hashlib.sha256(path.read_bytes()).hexdigest() == expected, f'unreviewed {path.name}')


def shared(d):
    digest, binary = (ROOT / 'bootstrap/form.sha256').read_text().split()
    require(binary == 'form', 'wrong compiler receipt')
    verified(FORM, digest)
    verified(KERNEL / 'EfiEntry.form', EFI_ENTRY)
    for folder, profile, root in [('chip', HARDWARE, KERNEL / 'XpsRaw.form'),
                                  ('group', DEVICES, HERE / 'Device.form')]:
        (d / folder).mkdir()
        run(d, FORM, '--assembly-set', '--architecture', profile, root, d / folder)
        require({str(p.relative_to(d)) for p in (d / folder).iterdir()} ==
                {p for p in ASSEMBLY if p.startswith(folder + '/')}, 'assembly inventory changed')
    for name, expected in ASSEMBLY.items():
        verified(d / name, expected)
    run(d, 'as', '--64', '--fatal-warnings', '-o', 'boundary.o', *ASSEMBLY)
    run(d, 'ld', '--fatal-warnings', '-shared', '-nostdlib', '--no-undefined', '--build-id=none',
        '-Bsymbolic', '-z', 'noexecstack', '-z', 'relro', '-z', 'now', '-s',
        '-o', 'boundary.so', 'boundary.o')
    library = d / 'boundary.so'
    verified(library, NATIVE)
    return c.CDLL(str(library))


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


def efi_inputs(leaf, features):
    # EfiEntry changes EAX, not ECX, between CPUID instructions. Do not
    # assume an unimplemented vendor leaf ignores the incoming subleaf.
    vendor = leaf(0x40000000, features)[1:]
    # EfiEntry checks the remaining CPU capabilities on both carriers.
    # The TCG vendor veto applies only to the external boot transport.
    top, _, selector, _ = leaf(0x80000000, vendor[1])
    require(top >= 0x80000001, 'no extended features leaf')
    if top >= 0x80000008:
        selector = leaf(0x80000008, selector)[2]
    extended = leaf(0x80000001, selector)[3]
    return features, vendor, top, extended


def embedded_cpu(features, top, extended):
    # Vendor-independent CPUID tests, not a paging, firmware or board check.
    return int(bool(features & (1 << 30)) and top >= 0x80000001 and
               extended & 0x100800 == 0x100800)


def efi_reference(features, b, c0, d, top, extended):
    # Model only the external carrier CPUID predicates. This is not a check
    # of firmware mappings, the paging mode, or the ability to boot.
    return int(embedded_cpu(features, top, extended) and (b, c0, d) == TCG)


def check_efi_keys(gate):
    # The one positive control and every single-bit neighbor use the
    # integer predicate only. Never issue instructions based on these.
    good = (1 << 30, *TCG, 0x80000001, (1 << 20) | (1 << 11))
    require(gate(*good) == efi_reference(*good) == 1, 'wrong EFI CPU positive control')
    for slot, bit in itertools.product(range(len(good)), range(32)):
        args = list(good)
        args[slot] ^= 1 << bit
        require(gate(*args) == efi_reference(*args), f'EFI CPU mismatch at {slot}:{bit}')
    return 1 + len(good) * 32


def efi_veto(cpu, vendor):
    # A disagreement at a single bit refutes the corresponding WSame.
    # Supply just that projection to the general veto of the flow plan.
    require(type(cpu) is int and cpu >= 0 and type(vendor) is tuple and len(vendor) == 3 and
            all(type(x) is int and 0 <= x < 2**32 for x in vendor), 'invalid signature inputs')
    require(vendor != TCG, 'matching signature has no veto witness')
    i = next(j for j in range(3) if vendor[j] != TCG[j])
    diff = vendor[i] ^ TCG[i]
    bit = (diff & -diff).bit_length() - 1
    args = ' '.join(map(hex, vendor))
    params = ' '.join(f'({name} : WSame {value:#x} {expected:#x})'
                      for name, value, expected in zip('bcd', vendor, TCG, strict=True))
    slot = ' '.join('(wHi Prop)' if bit & (1 << j) else '(wLo Prop)' for j in range(5, -1, -1))
    sides = 'XeUnit XeVoid' if vendor[i] & (1 << bit) else 'XeVoid XeUnit'
    return (f'theorem veto{cpu} : XeVeto {args} :=\n'
            f'  xeVeto {args} (fun {params} =>\n'
            f'    {"bcd"[i]} (fun (w : W64) => w Prop {slot} {sides}) xeProof)\n')


def attest_efi(d, observations):
    require(set(observations) == CPUS, 'incomplete EFI observations')
    for name in ('Words', 'XpsQueryPlan', 'XpsVeto'):
        shutil.copyfile(KERNEL / (name + '.form'), d / (name + '.form'))
    lines = ['import XpsVeto']
    for cpu in sorted(CPUS):
        features, vendor, top, extended = observations[cpu]
        require(top >= 0x80000001, 'no extended features leaf')
        lines += [f'theorem rng{cpu} : WSame (wAnd {features:#x} 0x40000000) 0x40000000 := by rfl',
                  f'theorem modes{cpu} : WSame (wAnd {extended:#x} 0x100800) 0x100800 := by rfl',
                  efi_veto(cpu, vendor)]
    source = '\n'.join(lines)
    path = d / 'EfiMeasured.form'
    path.write_text(source)
    run(d, FORM, '--check', path)
    # A proof for the observed CPUID cannot be reused for a TCG triple.
    old = 'theorem veto0 : XeVeto ' + ' '.join(map(hex, observations[0][1]))
    new = 'theorem veto0 : XeVeto ' + ' '.join(map(hex, TCG))
    bad = d / 'EfiMismatch.form'
    require(old != new and source.count(old) == 1, 'missing mismatch control')
    bad.write_text(source.replace(old, new))
    p = sp.run([FORM, '--check', bad], cwd=d, env=environment(d), capture_output=True, timeout=60)
    require(p.returncode == 1 and rejected_at(p.stderr, bad, 'veto0'), 'mismatched EFI veto accepted')
    return len(observations)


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
    gate = word(lib, 'xpsEfiCpu', 6)
    efi_cases = check_efi_keys(gate)
    cores, caches, apics, observations = [], {}, {}, {}
    passed = 0
    original = os.sched_getaffinity(0)
    require(original == CPUS, 'need access to all 16 logical CPUs')
    try:
        for cpu in sorted(CPUS):
            os.sched_setaffinity(0, {cpu})
            top, b, c0, d0 = leaf(0)
            ext_top = leaf(0x80000000)[0]
            require(os.sched_getaffinity(0) == {cpu} and top >= 31 and
                    struct.pack('<III', b, d0, c0) == b'GenuineIntel' and
                    ext_top >= 0x80000008, 'unsupported CPUID profile')
            sig, identity, ecx, edx = leaf(1)
            ext = leaf(7)[1]
            xcr = read_state()
            widths = leaf(0x80000008)[0]
            require(sig == 0xc06c2 and leaf(26)[0] >> 24 == (0x40 if cpu < 4 else 0x20) and
                    (word(lib, 'xpsPhysical')(widths), word(lib, 'xpsLinear')(widths)) == (46, 48),
                    'unexpected processor identity or address width')
            require(leaf(31)[1] and leaf(31)[2] >> 8 & 255 == 1, 'no thread topology level')
            apics[cpu] = leaf(31)[3]
            require(identity >> 24 == apics[cpu], 'CPUID.1 and CPUID.1F disagree on this APIC ID')
            observation = efi_inputs(leaf, ecx)
            _, vendor, maximum, extended = observation
            require(maximum == ext_top, 'unstable extended features limit')
            inputs = (ecx, *vendor, maximum, extended)
            require(ecx & (1 << 30) and extended & 0x100800 == 0x100800,
                    'reference RDRAND, NX or SYSCALL absent')
            decision = gate(*inputs)
            require(decision == efi_reference(*inputs) == 0 and vendor != TCG,
                    'unexpected reference CPU gate')
            passed += decision
            observations[cpu] = observation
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
            require(efi_inputs(leaf, leaf(1)[2]) == observation and leaf(31)[3] == apics[cpu] and
                    os.sched_getaffinity(0) == {cpu}, 'CPU changed')
    finally:
        os.sched_setaffinity(0, original)
    require(len(set(apics.values())) == 16, 'repeated x2APIC ID')
    groups = {check_cache(lib, cpu, i, entry, apics)
              for cpu, entries in caches.items() for i, entry in enumerate(entries)}
    require({g for l, g in groups if l == 2} ==
            {(0,), (1,), (2,), (3,), tuple(range(4, 8)), tuple(range(8, 12)), tuple(range(12, 16))}
            and {g for l, g in groups if l == 3} == {tuple(range(12))}, 'cache-sharing profile changed')
    vetoes = attest_efi(d, observations)
    efi = dict(test_loader_sha256=EFI_ENTRY, synthetic_cases=efi_cases,
               rdrand=sum(f >> 30 & 1 for f, _, _, _ in observations.values()),
               nx=sum(e >> 20 & 1 for _, _, _, e in observations.values()),
               syscall=sum(e >> 11 & 1 for _, _, _, e in observations.values()),
               tcg_signature_matches=sum(v == TCG for _, v, _, _ in observations.values()),
               external_cpuid_passed=passed, external_cpuid_refused=len(cores) - passed,
               external_form_vetoes=vetoes,
               embedded_cpuid_passed=sum(embedded_cpu(f, top, e)
                                          for f, _, top, e in observations.values()),
               physical_boot_attempted=False)
    return cores, apics, caches, len(cores) * len(cases), efi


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
        p = sp.run([FORM, '--check', bad], cwd=d, env=environment(d), capture_output=True, timeout=30)
        require(p.returncode == 1 and rejected_at(p.stderr, bad, declaration),
                'changed CPU evidence was not rejected at ' + declaration)
    return len(controls)


def guest_layout(apics, rows):
    # The physical APIC IDs must not be compacted to Linux CPU indices.
    # Report just the rounded span containing the fixed 1 MiB load, not
    # other memory addresses. Linux's map is NOT EFI allocation evidence.
    require(tuple(apics[i] for i in range(16)) == XPS_IDS, 'different reference APIC IDs')
    spans = [(start, pages) for kind, start, pages, _ in rows if kind == 7 and
             start <= 1 << 20 < start + pages * 4096]
    require(len(spans) == 1, 'missing or ambiguous low System RAM interval')
    start, pages = spans[0]
    mib = (start + pages * 4096 - (1 << 20)) >> 20
    return dict(apic_ids=list(XPS_IDS), linux_low_span_mib=mib,
                q35_low_mib=XPS_LOW_MIB, low_span_matches_fixture=mib == XPS_LOW_MIB,
                efi_allocations_observed=False)


def cpu_check(d, lib):
    machine = host()
    cores, apics, caches, calls, efi = exercise(d, lib)
    refused = attest(d, cores, apics, caches)
    layout = guest_layout(apics, host_rows())
    require(host() == machine, 'machine changed during observation')
    return dict(logical_cpus=len(cores), physical_bits=46, linear_bits=48,
                cpuid_cache_rows=sum(map(len, caches.values())), l2_groups=7,
                feature_keys=128, vpaddq_calls=calls, efi_entry=efi,
                form_attested=True, altered_reports_rejected=refused, guest_layout=layout)


def translation_check(lib):
    # Private synthetic page tables, not actual CR3, mappings or MMIO.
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
    p = sp.run([FORM, '--check', path], cwd=d, env=environment(d), stdout=sp.PIPE, stderr=sp.STDOUT, timeout=30)
    require(p.returncode == 1 and b'declaration domain10 failed type checking' in p.stdout,
            'changed group proof was not rejected')


def device_check(d, lib):
    peers, units = pci_snapshot()
    attest_devices(d, peers)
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
    with tempfile.TemporaryDirectory(dir=d, prefix='native-') as tmp:
        work = Path(tmp).resolve()
        lib = shared(work)
        return dict(architecture=HARDWARE, library_sha256=NATIVE,
                    cpu=cpu_check(work, lib), paging=translation_check(lib),
                    devices=device_check(work, lib), drop_in=False, physical_boot=False)


def main():
    with tempfile.TemporaryDirectory(prefix='xps-hardware-', dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        print(json.dumps(check(Path(tmp).resolve()), indent=2))


if __name__ == '__main__':
    main()
