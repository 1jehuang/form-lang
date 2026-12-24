#!/usr/bin/env python3
"""Native XPS proofs and observations for the EFI probe and OS relay. Never installs an image."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import struct
import subprocess as sp
import sys
import tempfile
import time

import clients
import hardware
import native
import scan
import snapshot
from native import BANNER, HERE, require

ROOT = HERE.parents[1]
FORM = ROOT / 'form'
EVENT = '2:eb48713d84ad1b03d0e037c74ae663e140d9802ad7bc24c4e8d08cb70594aed8 HandoffEntry Handoff'
FIRMWARE = ('2:6bc7902e7d12580a8bc50aee5e41c72c8f18d28830589af4db3e74caa44962fb '
            'ProbeEntry Probe MapEntry Map')
OVMF = Path('/usr/share/edk2/x64/OVMF.4m.fd')


def run(cwd, *cmd, timeout=90):
    p = sp.run(cmd, cwd=cwd, stdin=sp.DEVNULL, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=timeout)
    if p.returncode:
        raise RuntimeError(f'{cmd} failed ({p.returncode}): {p.stdout[-2048:].decode(errors="replace")}')
    return p.stdout


def section(d, obj, name):
    run(d, 'objcopy', '-O', 'binary', '-j', name, obj, 'section.bin')
    return (d / 'section.bin').read_bytes()


def linked_symbols(d, obj):
    lines = run(d, 'nm', '--defined-only', obj).decode().splitlines()
    return {n: int(a, 16) for a, _, n in (line.split() for line in lines)}


def check_adapters(text, symbols, adapters):
    # Absolute RVAs in the independently linked twin. The PE comparison
    # covers the entire same text, and no instruction is relocated.
    targets = {'efi_main': 'fk_1_inspect', 'fk_4_clip': 'form_page',
               'fk_3_readMap': None, 'fk_3_show': None}
    require(adapters.keys() == targets.keys(), 'unexpected adapter set')
    for name, dest in targets.items():
        record = adapters[name]
        start = symbols[name] - symbols['efi_main']
        code = bytes(record['bytes'])
        require(record['rva'] == symbols[name] and start >= 0 and code and
                text[start:start+len(code)] == code, f'{name}: not the checked adapter')
        require(record['direct'] == (symbols[dest] if dest else None),
                f'{name}: call target differs from the checked target')


def require_rejection(check, *args, label):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError(f'accepted {label}')


def validate(image, text, leaf, offset):
    """One exact image layout, NOT a parser or loader for arbitrary PE files."""
    def read(fmt, at):
        return struct.unpack_from('<' + fmt, image, at)

    pe, = read('I', 60)
    require(pe == 120 and image[:2] == b'MZ' and read('4sHHIIIHH', pe) ==
            (b'PE\0\0', 0x8664, 4, 0, 0, 0, 240, 0x22), 'unexpected COFF header')
    opt = pe + 24
    require(read('H', opt) == (0x20b,) and read('IIQII', opt + 16) ==
            (4096, 4096, 0x140000000, 4096, 512), 'wrong UEFI entry, base or alignment')
    require(read('II', opt + 56) == (0x15000, 1024) and read('H', opt + 68) == (10,),
            'expected EFI application and fixture layout')
    require(read('I', opt + 108) == (16,) and all(
        read('II', opt + 112 + 8*i) == ((0x14000, 12) if i == 5 else (0, 0))
        for i in range(16)), 'only the relocation directory is expected')
    require(0 < len(text) <= 4096 and 0 <= offset and leaf and text.count(leaf) == 1 and
            text[offset:offset+len(leaf)] == leaf, 'reference leaf missing from linked symbol')
    # One relocatable data pointer to reply, followed by zero-filled BSS.
    # Rebase never touches an instruction. No imports, W+X or overlay.
    layout = [(b'.text', 0x1000, len(text), 0x60000020, text, 0xcc),
              (b'.data', 0x2000, 8+32+65536+256, 0xc0000040, struct.pack('<Q', 0x140002008), 0),
              (b'.rodata', 0x13000, len(BANNER)+1, 0x40000040, BANNER + b'\0', 0),
              (b'.reloc', 0x14000, 12, 0x42000040, struct.pack('<IIHH', 0x2000, 12, 0xa000, 0), 0)]
    raw = 1024
    for i, (name, rva, size, flags, data, pad) in enumerate(layout):
        n = (len(data)+511) & ~511
        require(read('8s8I', opt + 240 + 40*i) ==
                (name.ljust(8, b'\0'), size, rva, n, raw, 0, 0, 0, flags), f'bad {name} layout')
        require(image[raw:raw+n] == data.ljust(n, bytes([pad])), f'bad {name} bytes')
        raw += n
    require(len(image) == raw, 'trailing or missing image data')
    # .rodata and .reloc are the last two 512-byte records just checked.
    return image[raw-1024:raw-1024+len(BANNER)+1]


# Fixed build witnesses, independent of the compiler under test. Seal complete
# reports (including CFG edges, entry PCs and ordered operations and effects), not totals.
WORK = {
    'Probe': '761475181d16c64beab63382104c997cafae62ced82ff346559721ece91cce5f',
    'Handoff': '20e5d95c67beb3c9c45b5e24beaaeb7aa8fd364e4eb5a738647ef57cb87f4400',
    'form_page': '1789c1729844904a92e024cbdc72a25b0ed266cef223e95da9c2ff5cd6689a9d',
}
PROCEDURES = {
    'Probe': '04dcf0513d65c397e99baa3cdb3db1ab59df164d09b340a672b1d988dc8bcf5a',
    'Map': '2ede31e47f9a7efbf6d6a2262bad2f6f58e8e8423960a8542875362f475e86c0',
    'Handoff': '4686f564801109f0b4e51598e560949c4d95282dade4cb92b9d370bee52f269d',
}


def check_work(reports, parts):
    require(reports.keys() == WORK.keys(), 'incomplete XPS work')
    for name, expected in WORK.items():
        require(digest(reports[name]) == expected, f'{name} work drift')
    for name, expected in PROCEDURES.items():
        require(digest(parts[name]) == expected, f'{name} procedure drift')
    for name, profile, ordinal in [('Probe', 'Probe', 1), ('Map', 'Probe', 3), ('Handoff', 'Handoff', 1)]:
        entry = parts[name + 'Entry']
        seal = f'machine module={ordinal} sha256={digest(entry)} effects='.encode()
        require(reports[profile].count(seal) == 1, f'{name} machine work drift')
    require(b'call=clip ' in reports['Probe'] and b'call form_page' in parts['MapEntry'].splitlines()
            and b'target=x86-64-direct ' in reports['form_page'], 'missing page edge')
    require(b'call=osScan ' in reports['Handoff'] and b'jmp fk_4_mapSummary' in parts['HandoffEntry'].splitlines()
            and b'work mapSummary ' in reports['Probe'], 'missing scan edge')


def work_closure(d):
    parts = {}
    reports = {}
    proofs = {}
    for stem, profile in [('Probe', FIRMWARE), ('Handoff', EVENT)]:
        for name in profile.split()[1:]:
            parts[name] = (d / (name + '.part.s')).read_bytes()
            if not name.endswith('Entry'):
                require(parts[name + 'Entry'] + parts[name] == (d / (name + '.s')).read_bytes(),
                        f'{name} assembly changed')
        report = run(d, FORM, '--cost', '--architecture', profile, HERE / (stem + 'Entry.form'))
        reports[stem] = report
        path = d / (stem + '.work')
        path.write_bytes(report)
        proofs[stem] = run(d, 'bash', ROOT / 'scripts/kernel/check-effects.sh', path).decode().strip()
    reports['form_page'] = run(d, FORM, '--cost', '--object', 'form_page', '--return', '4,5',
                               ROOT / 'FormLang/XpsPage.form')
    check_work(reports, parts)
    # Q and R both have effect i. The complete report must distinguish them.
    require_rejection(check_work, dict(reports, Probe=reports['Probe'].replace(
        b' ops=xQz', b' ops=xRz', 1)), parts, label='wrong operation with unchanged effects')
    require_rejection(check_work, dict(reports, Probe=reports['Probe'].replace(b'ppSi', b'piSp', 1)),
                      parts, label='permuted raw effects')
    require_rejection(check_work, reports, dict(parts, HandoffEntry=parts['HandoffEntry'].replace(
        b'fk_4_mapSummary', b'fk_4_badSummary')), label='wrong tail target')
    require_rejection(check_work, dict(reports, form_page=reports['form_page'].replace(
        b'native_read_bytes=56', b'native_read_bytes=48')), parts, label='missing SysV return read')
    require_rejection(check_work, dict(Probe=reports['Probe'], Handoff=reports['Handoff']), parts,
                      label='absent object work')
    check_work(reports, parts)
    # The caller's c already counts its return-address write. The object
    # consumes it on ret. osScan tail-jumps without a second call charge.
    return dict(sha256=WORK, proofs=proofs, clip_call='form_page', osScan_jump='mapSummary',
                object_work=reports['form_page'].decode().splitlines(),
                excluded_bodies=['UEFI callbacks', 'syscall handlers'])


def assembly(d, stem, profile):
    # Isolate raw ABI bridges from ordinary procedures. Each module is
    # checked against the same complete v2 profile before assembly.
    parts = []
    for name in (stem + 'Entry', stem):
        part = d / (name + '.part.s')
        run(d, FORM, '--assembly', '--architecture', profile, HERE / (name + '.form'), part)
        parts.append(part.read_bytes())
    (d / (stem + '.s')).write_bytes(b''.join(parts))


def build(d):
    # Keep a fixed independent object reference across the migration. The
    # instruction semantics are proved against fresh bytes, not this hash.
    run(d, FORM, '--object', 'form_page', '--return', '4,5', ROOT / 'FormLang/XpsPage.form', 'reference.o')
    require(digest((d / 'reference.o').read_bytes()) ==
            '7703a3e0d9e4a8d1db422719d7dc06196f17890551aa8e01b60a7531054a3a72', 'page object drift')
    adapters = {
        'efi_main': dict(rva=0x1000, direct=0x1551,
                         bytes=bytes.fromhex('57564883ec084889d7e8430500004883c4085e5fc3')),
        'fk_3_readMap': dict(rva=0x1015, direct=None, bytes=bytes.fromhex(
            '4883ec284889f14c8d46084c8d4e10488d46184889442420ffd74883c428c3')),
        'fk_3_show': dict(rva=0x1034, direct=None, bytes=bytes.fromhex('4883ec284889f1ffd74883c428c3')),
        'fk_4_clip': dict(rva=0x174c, direct=0x1b80,
                          bytes=bytes.fromhex('4883ec08e82b0400004883c40848c1e2204809d0c3')),
    }
    run(d, FORM, '--check', HERE / 'Layout.form')
    run(d, FORM, '--object', 'form_page', '--return', '4,5', '--reference', 'reference.o',
        ROOT / 'FormLang/XpsPage.form', 'page.o')
    require((d / 'page.o').read_bytes() == (d / 'reference.o').read_bytes(), 'different Form object')
    for stem in ('Probe', 'Map'):
        assembly(d, stem, FIRMWARE)
        for target, extension in [('x86_64-pc-win32', '.obj'), ('x86_64-linux-gnu', '.o')]:
            run(d, 'clang', '-target', target, '-c', stem + '.s', '-o', stem + extension)
    run(d, 'objcopy', '-O', 'pe-x86-64', '-j', '.text', 'page.o', 'Page.obj')
    run(d, 'lld-link', '/nodefaultlib', '/machine:x64', '/subsystem:efi_application',
        '/entry:efi_main', '/timestamp:0', '/section:.rodata,R', '/out:Probe.efi',
        'Probe.obj', 'Map.obj', 'Page.obj')
    run(d, 'cc', '-nostdlib', '-shared', '-Wl,-T,' + str(HERE / 'twin.ld'),
        '-Wl,-z,noexecstack,-Bsymbolic', 'Probe.o', 'Map.o', 'page.o', '-o', 'twin.so')
    run(d, 'cc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2', '-fPIC', '-shared',
        '-Wl,-z,defs,-z,noexecstack,-rpath,$ORIGIN', '-L.', HERE / 'fixture.c',
        '-l:twin.so', '-lz', '-o', 'fixture.so')
    text = section(d, 'twin.so', '.formcode')
    leaf = section(d, 'reference.o', '.text')
    symbols = linked_symbols(d, 'twin.so')
    require(symbols['efi_main'] == 0x1000 and symbols['replyAddress'] == 0x2000 and
            symbols['reply'] == 0x2008 and symbols['banner'] == 0x13000, 'ELF layout drift')
    offset = symbols['form_page'] - symbols['efi_main']
    image = (d / 'Probe.efi').read_bytes()
    banner = validate(image, text, leaf, offset)
    check_adapters(text, symbols, adapters)
    # An assembly change shared by both links passes their equality test.
    # Check the independent byte and direct-target gates on private copies.
    for name, record in adapters.items():
        for i in range(len(record['bytes'])):
            changed = bytearray(text)
            changed[symbols[name] - symbols['efi_main'] + i] ^= 1
            require_rejection(check_adapters, changed, symbols, adapters, label=f'{name} drift at +{i}')
    for name in ('fk_1_inspect', 'form_page'):
        moved = symbols.copy()
        moved[name] += 1
        require_rejection(check_adapters, text, moved, adapters, label=f'moved {name}')
    pe, = struct.unpack_from('<I', image, 60)
    first = pe + 24 + 240
    # Mutate only private copies. Never launch changed code.
    for i in (pe+4, pe+24+16, pe+24+68, pe+24+120, first+36, 1024, 1024+offset,
              len(image)-1536, len(image)-1024, len(image)-1024+len(BANNER), len(image)-504):
        bad = bytearray(image)
        bad[i] ^= 1
        require_rejection(validate, bad, text, leaf, offset, label=f'PE mutation at {i}')
    spans = {name: len(record['bytes']) for name, record in adapters.items()}
    return image, text, dict(spans, form_page=len(leaf)), banner


def kernel_build(d):
    # Use the real pinned supervisor builder in a private tree. Do not
    # replace the developer's .lake/serverless publications or reuse an
    # unchecked launcher. Keep the supervisor link check and its pin with
    # the builder; do not synthesize a pin from the freshly linked ELF.
    root = d / 'guest'
    src = root / 'scripts/kernel'
    src.mkdir(parents=True)
    (root / 'bootstrap').mkdir()
    shutil.copy(FORM, root)
    shutil.copy(ROOT / 'bootstrap/form.sha256', root / 'bootstrap')
    for name in ('build.sh', 'check-link.sh', 'linked.sha256'):
        shutil.copy(hardware.KERNEL / name, src)
    for path in hardware.KERNEL.glob('*.form'):
        shutil.copyfile(path, src / path.name)
    run(root, 'bash', 'scripts/kernel/build.sh', 'form-kernel', timeout=420)
    return root / '.lake/serverless'


def check_jump(code, start, target):
    require(len(code) == 5 and code[0] == 0xe9 and
            start + 5 + struct.unpack_from('<i', code, 1)[0] == target,
            'event relay does not jump to the linked mapSummary')


def link_relay(d, text):
    # Same Map.o and page.o. Probe.o stays in the link to preserve all
    # displacements. Only the scan is called here, never the EFI entry.
    assembly(d, 'Handoff', EVENT)
    run(d, 'as', '--64', '-o', 'Handoff.o', 'Handoff.s')
    run(d, 'ld', '-z', 'noexecstack', '-T', HERE / 'twin.ld', 'Probe.o', 'Map.o', 'page.o',
        'Handoff.o', '-o', 'relay')
    app = d / 'relay'
    require(section(d, app, '.formcode') == text, 'guest firmware code differs')
    syms = linked_symbols(d, app)
    start, target = syms['fk_4_osScan'], syms['fk_4_mapSummary']
    require(0 <= target - syms['efi_main'] < len(text) and target == syms['mapSummary'],
            'unexpected guest scan entry')
    code = section(d, app, '.text')
    offset = start - syms['_start']
    jump = code[offset:offset+5]
    check_jump(jump, start, target)
    require_rejection(check_jump, jump, start, target + 1, label='shifted OS scan target')
    return app


def frame(data):
    return struct.pack('<Q', len(data)) + data


def host_readback(app, rows, word):
    # Private snapshot: direct Linux execution only, no launcher, no file
    # redirects, no raw response in logs. Scan the exact witnessed order.
    data = native.pack(rows[::-1], 48)
    p = sp.run([app], cwd=app.parent, input=frame(data), capture_output=True, timeout=60)
    require(p.returncode == 0 and not p.stderr and p.stdout == struct.pack('<Q', word),
            'host event response differs from the native scan')
    return snapshot.confirm(rows, word, p.stdout, app.parent / 'reference.o')


def handoff(d, app, text, portable):
    # This function has no private input. Only these public bytes can be
    # passed through --stdin, even in the full XPS run.

    pkg = kernel_build(d)
    launcher = pkg / 'form-kernel'
    files = (app, launcher, pkg / 'form-kernel.elf', pkg / 'Probe')
    hashes = [digest(path.read_bytes()) for path in files]
    rows = snapshot.public_rows()
    data = native.pack(rows[::-1], 48)
    word = (4 << 32) | 256
    require(native.reference(rows) == word and len(data) == 240, 'public fixture drift')
    full = [(7, n * 4096, 1, 0) for n in range(256, 256 + 1024)]
    hit = frame(data)
    cases = [(hit, 0, struct.pack('<Q', word)),
             (frame(native.pack(full, 48)), 0, struct.pack('<Q', native.reference(full))),
             (hit[:7], 2, b''), (frame(b''), 2, b''), (hit[:-1], 2, b''),
             (hit + b'!', 2, b''), (struct.pack('<Q', 49153), 2, b''),
             (frame(data[:-1]), 3, b''), (frame(data[:48] * 5), 3, b''),
             (frame(native.pack([(0, p, n, 0) for _, p, n, _ in rows], 48)), 4, b'')]
    backends = ['linux', 'tcg'] if portable else ['linux', 'kvm', 'tcg']
    for backend in backends:
        cwd = d / ('run-' + backend)
        cwd.mkdir()
        prefix = [] if backend == 'linux' else [launcher, '--' + backend, '--stdin', '--']
        for payload, status, output in cases:
            p = sp.run([*prefix, app], cwd=cwd, input=payload, capture_output=True, timeout=60)
            require((p.returncode, p.stdout, p.stderr) == (status, output, b''),
                    f'{backend}: expected handoff status {status}, got {p.returncode}, {len(p.stdout)} bytes')
        # The repository's standard unprivileged ABI regression includes
        # a two-page boundary, eventfd, poll, private fork and a pipe.
        probe = [] if backend == 'linux' else [launcher, '--' + backend, '--']
        require(run(cwd, *probe, pkg / 'Probe') == b'FORM PROBE PASS\n', 'ABI probe failed: ' + backend)
    require(hashes == [digest(path.read_bytes()) for path in files], 'guest artifacts changed')
    return dict(architecture=EVENT, backends=backends, guests_public_only=True, shared_bytes=len(text),
                relay_cases=len(cases) * len(backends), abi_checks=len(backends),
                relay_sha256=hashes[0], kernel_sha256=hashes[2], abi_sha256=hashes[3])


def media(d, image):
    # mtools operates only on a new regular file in the private directory.
    with (d / 'probe.fat').open('xb') as f:
        f.truncate(32 << 20)
    run(d, 'mformat', '-i', 'probe.fat', '-v', 'FORMPROBE', '::')
    run(d, 'mmd', '-i', 'probe.fat', '::/EFI', '::/EFI/BOOT')
    fallback = '::/EFI/BOOT/BOOTX64.EFI'
    run(d, 'mcopy', '-i', 'probe.fat', 'Probe.efi', fallback)
    require(run(d, 'mtype', '-i', 'probe.fat', fallback) == image, 'FAT readback drift')


def boot(d, accel, mib):
    # No fallback accelerator, host disks, network, writable flash, or NVRAM.
    cmd = ['qemu-system-x86_64', '-no-user-config', '-nodefaults', '-no-reboot',
           '-machine', 'q35,accel=' + accel, '-cpu', 'host' if accel == 'kvm' else 'max',
           '-m', str(mib), '-smp', '1', '-bios', OVMF, '-display', 'none', '-net', 'none',
           '-serial', 'stdio', '-monitor', 'none',
           '-drive', 'file=probe.fat,format=raw,if=none,id=probe,readonly=on',
           '-device', 'virtio-blk-pci,drive=probe,bootindex=1']
    menu = re.compile(rb'BdsDxe: starting Boot[0-9A-Fa-f]{4} "BootManagerMenuApp"')
    log = bytearray()
    with sp.Popen(cmd, cwd=d, stdin=sp.DEVNULL, stdout=sp.PIPE, stderr=sp.STDOUT) as proc:
        try:
            with selectors.DefaultSelector() as events:
                events.register(proc.stdout, selectors.EVENT_READ)
                deadline = time.monotonic() + 30
                while not menu.search(log) and len(log) < 65536:
                    left = deadline - time.monotonic()
                    if left <= 0 or not events.select(left):
                        break
                    chunk = os.read(proc.stdout.fileno(), 4096)
                    if not chunk:
                        break
                    log.extend(chunk)
        finally:
            proc.terminate()
            try:
                proc.wait(3)
            except sp.TimeoutExpired:
                proc.kill()
                proc.wait()
    report = re.search(rb'(?m)^' + re.escape(BANNER) + rb'(\d+) (\d+) (\d+) (\d+)\r*\n', log)
    require(report and log.count(BANNER) == 1 and menu.search(log, report.end()) and
            b'Exception' not in log and b'failed to start' not in log,
            f'{accel}/{mib}: no clean probe and menu sequence: {bytes(log[:512])!r}')
    cpuid, rows, stride, pages = map(int, report.groups())
    require(0 < rows <= 1024 and 40 <= stride and not stride % 8 and
            rows * stride <= 65536 and 0 < pages < mib * 256, 'invalid OVMF report')
    return dict(accel=accel, mib=mib, cpuid=cpuid, rows=rows, stride=stride, pages=pages)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def check(d, portable, scanner_only=False):
    form_hash = digest(FORM.read_bytes())
    firmware_hash = None if scanner_only else digest(OVMF.read_bytes())
    if not portable and not scanner_only:
        run(ROOT, sys.executable, '-B', 'scripts/check-xps388h.py')
    image, text, spans, banner = build(d)
    symbols = linked_symbols(d, 'twin.so')
    scanner = scan.check(text, symbols, d / 'reference.o')
    targets = ('fk_4_clip', 'fk_5_overlaps', 'fk_4_mapSummary', 'form_page')
    for name in targets:
        moved = symbols.copy()
        moved[name] += 1
        require_rejection(scan.linked_bytes, text, moved, label=f'shifted {name}')
    scanner['displacements_rejected'] = len(targets)
    app = link_relay(d, text)
    work = work_closure(d)
    relay = app.read_bytes()
    callers = clients.check(relay, linked_symbols(d, app), text, section(d, app, '.text'), banner)
    require((d / 'Probe.efi').read_bytes() == image and app.read_bytes() == relay, 'changed after verification')
    evidence = dict(work=work, architecture=FIRMWARE, os_architecture=EVENT, clients=callers,
                    efi_sha256=digest(image), text_sha256=digest(text), text_bytes=len(text),
                    scanner=scanner, reference_spans=spans,
                    form_sha256=form_hash, physical_boot=False)
    if scanner_only:
        require(digest(FORM.read_bytes()) == form_hash, 'Form changed during scanner check')
        return dict(evidence, scanner_only=True, relay_sha256=digest(app.read_bytes()))
    media(d, image)
    evidence.update(ovmf_sha256=firmware_hash, snapshot_controls=snapshot.controls())
    if portable:
        probe = native.Probe(d, text)
        probe.controls()
        probe.check_text()
        evidence['portable_fixture_entries'] = probe.calls
        rows = snapshot.public_rows()
        evidence['portable_readback'] = host_readback(app, rows, native.reference(rows))
    else:
        report, rows, word = native.check(d, text)
        receipt = host_readback(app, rows, word)
        # Independently re-check the normalized snapshot without the program or reply.
        snapshot.verify(snapshot.certificate(rows, word))
        evidence['xps'] = dict(report, form_confirmed_snapshot=True, form_snapshot=receipt,
                               hardware=hardware.check(d))
    evidence['handoff'] = handoff(d, app, text, portable)
    boots = []
    for accel in (['tcg'] if portable else ['kvm', 'tcg']):
        with ThreadPoolExecutor(max_workers=2) as pool:
            lo, hi = pool.map(lambda mib: boot(d, accel, mib), [256, 384])
        require(lo['cpuid'] == hi['cpuid'] and hi['pages'] - lo['pages'] == 128*256,
                'unexpected OVMF CPU or 128 MiB page delta')
        if accel == 'kvm':
            require(lo['cpuid'] == evidence['xps']['cpuid'], 'KVM signature differs from XPS')
        boots.extend([lo, hi])
    require((d / 'Probe.efi').read_bytes() == image, 'image changed during check')
    require(run(d, 'mtype', '-i', 'probe.fat', '::/EFI/BOOT/BOOTX64.EFI') == image,
            'guest drive contents changed')
    require((digest(FORM.read_bytes()), digest(OVMF.read_bytes())) == (form_hash, firmware_hash),
            'Form or OVMF changed during check')
    evidence['ovmf'] = boots
    return evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--portable', action='store_true', help='fixture and TCG, no XPS claim')
    mode.add_argument('--scanner-only', action='store_true',
                      help='verify scanner and both callers without launching images or guests')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='form-xps-', dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        print(json.dumps(check(Path(work).resolve(), args.portable, args.scanner_only), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
