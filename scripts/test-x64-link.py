#!/usr/bin/env python3
"""Exercise the strict native x86-64 object gate with one private faulty rebuild."""
import argparse
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TEXT = 64


def run(directory, compiler, *args, reject=False):
    result = subprocess.run([compiler, *args], cwd=directory, timeout=120,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        if result.returncode <= 0 or b'x86-64 translation' not in result.stdout:
            raise RuntimeError(f'{args}: expected translation rejection: {result.stdout[-500:]}')
    elif result.returncode:
        raise RuntimeError(f'{args}: {result.stdout[-500:]}')


def cases(double, spill, loop, pair):
    # Guard the instruction recipes so offsets cannot silently drift.
    sh = struct.unpack_from('<Q', double, 40)[0]
    literal = struct.pack('<Q', 1234567890123456789)
    if (double[84:88] != bytes.fromhex('48 8d 14 37') or
            double[119] != 0xc3 or double[sh+96] != 56 or
            spill[TEXT+2] != 0x50 or
            spill[TEXT+246:TEXT+251] != bytes.fromhex('49 8d 63 70 c3') or
            pair[TEXT+10:TEXT+20] != b'\x49\xbf' + struct.pack('<Q', 4096) or
            pair[TEXT+42:TEXT+48] != bytes.fromhex('48 89 d0 48 89 ca')):
        raise ValueError('unexpected object layout')
    yield 'magic', double, 0
    yield 'text size', double, sh+96
    yield 'symbol', double, double.index(b'probe\0')
    yield 'addition', double, TEXT+23
    yield 'return', double, TEXT+55
    yield 'stack push', spill, TEXT+2
    yield 'literal', spill, spill.index(literal, TEXT)+7
    yield 'spill slot', spill, spill.index(bytes.fromhex('49 89 43 98'), TEXT)+3
    yield 'spill restore rsp', spill, TEXT+249
    yield 'base immediate', pair, TEXT+13
    yield 'return move rax', pair, TEXT+44
    yield 'paired return rdx', pair, TEXT+47
    yield 'disp32', loop, loop.index(bytes.fromhex('e9 a3 ff ff ff'), TEXT)+4


def test(d, compiler):
    shutil.copytree(ROOT/'bootstrap', d/'bootstrap')
    for module in (ROOT/'FormLang').glob('*.form'):
        shutil.copyfile(module, d/module.name)
    shutil.copyfile(ROOT/'examples/double.form', d/'Double.form')
    (d/'Spill.form').write_text(''.join(f'S L {i} {i}\n' for i in range(13)) +
                                'L 13 1234567890123456789\n'
                                'theorem big : out13 = 1234567890123456789 by affine\n')
    (d/'Pair.form').write_text((d/'Double.form').read_text() +
                               '\ntheorem second : out3 = 7 by affine\n')
    sources = {}
    for source, reg, *extra in [('Double.form', '2'), ('Spill.form', '13'),
                                ('KernelReady.form', '20'), ('Pair.form', '2,3', '--base', '4096')]:
        options = ('--object', 'probe', *extra, '--return', reg)
        run(d, compiler, *options, source, 'baseline.o')
        sources[(d/'baseline.o').read_bytes()] = (source, options)

    # Only one byte cell changes, selected by the first source filename letter.
    injection = ['ch = [70]', 'ch = [ch]']
    probes = {}
    for i, (name, data, index) in enumerate(cases(*sources)):
        key = chr(ord('a')+i)
        source = key+'Fault.form'
        shutil.copyfile(d/sources[data][0], d/source)
        probes[source] = name, sources[data][1]
        injection.extend([f'if ch != {ord(key)} goto fault_{key}',
                          f'[{4000000+index}] = {data[index] ^ 1}', f'fault_{key}:'])
    module = d/'bootstrap/elf64.form'
    text = module.read_text()
    label = '\nobject_check:\n'
    if text.count(label) != 1:
        raise ValueError('expected one object_check label')
    module.write_text(text.replace(label, label+'\n'.join(injection)+'\n'))
    faulty = d/'faulty'
    run(d, compiler, '--rebuild', faulty.name)
    for flags in [(), ('--unverified',)]:
        print('testing', *flags or ('default',))
        for data, (source, options) in sources.items():
            run(d, faulty, *flags, *options, source, 'clean.o')
            if (d/'clean.o').read_bytes() != data:
                raise RuntimeError(f'{source}: control object changed')
        for source, (name, options) in probes.items():
            output = d/'old.o'
            output.write_bytes(b'previous output')
            run(d, faulty, *flags, *options, source, output.name, reject=True)
            if output.read_bytes() != b'previous output':
                raise RuntimeError(f'{name}: replaced previous output')
            print(f'rejected {name}, preserved previous output')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT/'form')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='x64-link-') as tmp:
        test(Path(tmp), args.compiler.resolve())
