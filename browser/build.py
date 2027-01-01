#!/usr/bin/env python3
"""Build a pinned Form browser, never regenerate or infer its contracts here."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))  # Also when invoked with -I for guest staging.
try:
    from browser import document_proof, machine_proof, native, proof_sources
finally:
    sys.path.pop(0)

FORM = HERE.parent / 'form'
OUT = HERE / 'out'
BINARY = OUT / 'form-browser'
LIBS = ('sdl2', 'wayland-client', 'freetype2', 'libjpeg', 'libwebp', 'libcurl')
PAGES = ('index.html', 'guide.html', 'workshop.html', 'sighting.html', 'card.html', 'reader.css')
PLATFORM = ('main', 'mobile', 'agent', 'observe', 'form_plan', 'session', 'transport', 'resource', 'isolate', 'font',
            'image', 'inspect', 'render', 'chrome', 'presenter', 'gui')


def bridge(directory, modules, source=HERE):
    """Project the shared, all-word layouts into the platform adapter's C ABI."""
    rows = ['#pragma once', '#include <stdint.h>', 'typedef uint64_t Word;',
            '_Static_assert(sizeof(void *) == sizeof(Word), "64-bit host");']
    frame = (source / 'FrameTypes.form').read_text().split('layout Request where')[0]
    text = re.sub(r'#.*', '', (source / 'Types.form').read_text() + '\n' + frame)
    for name, body in re.findall(r'^layout (\w+) where\b(.*?)(?=^\S|\Z)', text, re.M | re.S):
        if name == 'Frame':
            name = 'RendererState'
        entries = re.split(r'\s*;\s*', body.strip())
        fields = []
        for item in entries:
            match = re.fullmatch(r'(\w+)\s*:\s*8', item)
            if not match:
                raise ValueError(f'non-word field in {name}: {item}')
            fields.append(match[1])
        rows.append(f'typedef struct {{ Word {", ".join(fields)}; }} {name};')
        rows.append(f'_Static_assert(sizeof({name}) == {8 * len(fields)}, "{name} layout");')
    for module in modules:
        for line in (source / (module + '.form')).read_text().splitlines():
            # Project the same label association used by Form hit testing.
            if line.startswith(('proc br', 'proc baLabeled ')):
                _, name, *args = line.partition('#')[0].split()
                signature = ', '.join(['Word'] * len(args)) or 'void'
                rows.append(f'Word {name}({signature});')
    (directory / 'bridge.h').write_text('\n'.join(rows) + '\n')


RENDERER_CLAIMS = (
    'ArchTotal_rfStable', 'ArchTotalProof_rfStable', 'ArchLaw_stableColors', 'stableImmediate',
    'cwArithmetic', 'cwCountdown', 'cwReady', 'cwPalette', 'cwPointFrame', 'cwWideFrame',
    'packedSurface', 'packedLayout', 'ramAddressExact', 'layerRGB', 'pxObserved',
    'cwPaintBytes', 'cwCommitBytes', 'retainedPublication', 'cwPublication',
    'ramPixel', 'ramPixels', 'ramTransfer', 'ramResult', 'stableRam', 'ArchLaw_stableRam',
)


def renderer_receipts(report):
    """Require the positive, axiom-free checked terms, not just assembly."""
    if 'axioms:' in report:
        raise SystemExit('browser: unexpected architecture axiom dependency')
    lines = Counter(report.splitlines())
    for name in RENDERER_CLAIMS:
        if lines[f'checked {name} by term'] != 1:
            raise SystemExit(f'browser: missing or repeated renderer claim: {name}')


def component(source, contracts, assembly):
    """Admit a whole v2 call closure. Never infer the profile from its sources."""
    pin = (contracts / 'profile.pin').read_text().strip()
    raw = (contracts / 'Profile.form').read_bytes()
    fields = pin.split()
    # A new source hash cannot replace the reviewed contract or admit an
    # unproved foreign call. Form checks the key, footer and ordered closure.
    expected = '2:' + sha256(raw).hexdigest() + ':[0-9a-f]{64}'
    if (len(fields) < 2 or not re.fullmatch(expected, fields[0]) or
            fields[1] != 'Core' or len(set(fields[1:])) != len(fields) - 1 or
            any(line.startswith(b'trust ') for line in raw.splitlines())):
        raise SystemExit(f'browser: invalid architecture or pin in {contracts}')
    (source / 'Profile.form').write_bytes(raw)
    assembly.mkdir()
    # Select Display for diagnostics. The approved order and single joint
    # assembly set (including Core first) are still fixed by the pin.
    result = subprocess.run([FORM, '--assembly-set', '--architecture', pin,
                             source / 'Display.form', assembly],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise SystemExit(result.stdout[-700:] + f'\nForm rejected the profile in {contracts}')
    renderer_receipts(result.stdout)
    return {name: assembly / (name + '.s') for name in fields[1:]}


def assemble(directory):
    # One private snapshot, one checked call graph, one emission per module.
    source = directory / 'form'
    proof_sources.snapshot(source)
    objects = component(source, HERE, directory / 'assembly')
    bridge(directory, objects, source)
    return list(objects.values())


def link(work, exe, extra=()):
    sources = assemble(work)
    flags = shlex.split(subprocess.check_output(
        ['pkg-config', '--cflags', '--libs', *LIBS], text=True))
    subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-D_GNU_SOURCE', '-O2',
                    '-Wall', '-Wextra', '-Werror', '-fstack-protector-strong',
                    '-fPIE', '-pie', '-Wl,--emit-relocs,-z,noexecstack,-z,relro,-z,now', '-I', work,
                    *(HERE / (name + '.c') for name in PLATFORM), *sources, *extra, '-o', exe, *flags, '-lm'],
                   check=True, env=dict(os.environ, TMPDIR=str(work)))


def build(output=OUT):
    output.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='build-', dir=output) as tmp:
        work = Path(tmp)
        exe = work / BINARY.name
        pin = (HERE / 'profile.pin').read_text()
        link(work, exe)
        # Never publish a test link, or let a successful front-end proof
        # stand in for readback of the actual mapped program.
        image = exe.read_bytes()
        machine_proof.check(image, work / 'form', pin)
        document_proof.check(exe, work / 'form')
        if exe.read_bytes() != image:
            raise ValueError('browser: candidate changed while checking document evidence')
        pages = output / 'pages'
        pages.mkdir(exist_ok=True)
        files = [(HERE / 'pages' / name, name) for name in PAGES]
        files.append((HERE.parent / 'assets/form-mark-dark.png', 'mark.png'))
        for src, name in files:
            shutil.copyfile(src, work / name)
            (work / name).replace(pages / name)
        exe.replace(output / BINARY.name)
    return output / BINARY.name


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--output', type=Path, default=OUT)
    print(build(args.parse_args().output.resolve()))
