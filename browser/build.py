#!/usr/bin/env python3
"""Build a pinned Form browser, never regenerate or infer its contracts here."""
from hashlib import sha256
from pathlib import Path
import argparse
import os
import re
import shlex
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORM = HERE.parent / 'form'
OUT = HERE / 'out'
BINARY = OUT / 'form-browser'
LIBS = ('sdl2', 'wayland-client', 'freetype2', 'libpng', 'libjpeg', 'libcurl')
PAGES = ('index.html', 'guide.html', 'workshop.html', 'reader.css')
PLATFORM = ('main', 'session', 'transport', 'resource', 'isolate', 'font',
            'image', 'inspect', 'render', 'chrome', 'presenter', 'gui')


def bridge(directory, modules, source=HERE):
    """Project the shared, all-word layouts into the platform adapter's C ABI."""
    rows = ['#pragma once', '#include <stdint.h>', 'typedef uint64_t Word;',
            '_Static_assert(sizeof(void *) == sizeof(Word), "64-bit host");']
    text = re.sub(r'#.*', '', (source / 'Types.form').read_text())
    for name, body in re.findall(r'^layout (\w+) where\b(.*?)(?=^\S|\Z)', text, re.M | re.S):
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
            if line.startswith('proc br'):
                _, name, *args = line.partition('#')[0].split()
                signature = ', '.join(['Word'] * len(args)) or 'void'
                rows.append(f'Word {name}({signature});')
    (directory / 'bridge.h').write_text('\n'.join(rows) + '\n')


def assemble(directory):
    source = directory / 'form'
    source.mkdir()
    for path in HERE.glob('*.form'):
        shutil.copyfile(path, source / path.name)
    pin = (HERE / 'profile.pin').read_text().strip()
    key, *modules = pin.split()
    raw = (source / 'Profile.form').read_bytes()
    if not modules or key != '2:' + sha256(raw).hexdigest():
        raise SystemExit('browser: architecture differs from profile.pin')
    assembly = directory / 'assembly'
    assembly.mkdir()
    result = subprocess.run([FORM, '--assembly-set', '--architecture', pin,
                             source / (modules[0] + '.form'), assembly],
                            stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise SystemExit(result.stdout[-700:] + '\nForm rejected the browser profile')
    bridge(directory, modules, source)
    return [assembly / (name + '.s') for name in modules]


def link(work, exe, extra=()):
    sources = assemble(work)
    flags = shlex.split(subprocess.check_output(
        ['pkg-config', '--cflags', '--libs', *LIBS], text=True))
    subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-D_GNU_SOURCE', '-O2',
                    '-Wall', '-Wextra', '-Werror', '-fstack-protector-strong',
                    '-Wl,-z,noexecstack,-z,relro,-z,now', '-I', work,
                    *(HERE / (name + '.c') for name in PLATFORM), *sources, *extra, '-o', exe, *flags],
                   check=True, env=dict(os.environ, TMPDIR=str(work)))


def build(output=OUT):
    output.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='build-', dir=output) as tmp:
        work = Path(tmp)
        exe = work / BINARY.name
        link(work, exe)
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
