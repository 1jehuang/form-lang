#!/usr/bin/env python3
"""Exercise the strict native RV64 ELF gate with one private faulty rebuild."""
import argparse
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAYLOAD = 5120


def run(directory, compiler, *args, reject=False):
    result = subprocess.run([compiler, *args], cwd=directory, timeout=120,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        if result.returncode <= 0 or b'RV64 translation' not in result.stdout:
            raise RuntimeError(f'{args}: expected translation rejection: {result.stdout[-500:]}')
    elif result.returncode:
        raise RuntimeError(f'{args}: {result.stdout[-500:]}')


def cases(double, loop, wide, edges):
    # ELF64 program header at byte 64, p_filesz at +32. Payload offsets
    # below refer to these specific fixtures, not arbitrary RV64 programs.
    if (double[24] != len(double)*4 - 4096 or double[-1] != 0x73 or
            double[PAYLOAD] & 127 != 0x33 or double[PAYLOAD+2] & 127 != 0x13 or
            len(wide) <= PAYLOAD+2):
        raise ValueError('unexpected ELF layout or literal recipe')
    yield 'magic', double, 0, 1
    yield 'entry-address', double, 6, 4
    # Loaded image starts at word 1024, trap vector at +0x800 bytes.
    for name, index, expected, mask in [
            ('entry', 1024, 0x802b7, 1 << 12),
            ('padding', 1535, 0, 1),
            ('trap', 1536, 0xb0202373, 1 << 7),
            ('page-table-link', 3072, 0x20000c01, 1 << 10),
            ('page-mapping', PAYLOAD-2, 0x200bfcc7, 1 << 10)]:
        if double[index] != expected:
            raise ValueError(f'unexpected {name} layout')
        yield name, double, index, mask
    shift = next(i for i in range(PAYLOAD, len(edges)) if edges[i] & 0x707f == 0x1013)
    yield 'shift', edges, shift, 1 << 20
    yield 'filesz', double, 24, 4
    yield 'opcode', double, PAYLOAD, 0x20
    yield 'destination', double, PAYLOAD, 1 << 7
    yield 'immediate', double, PAYLOAD+2, 1 << 20
    yield 'ecall', double, len(double)-1, 1 << 20
    yield 'wide', wide, len(wide)-2, 1 << 20
    for name, opcode, mask in [('load', 3, 1 << 15), ('store', 35, 1 << 20),
                               ('branch', 99, 1 << 9), ('forward', 111, 1 << 21),
                               ('back', 111, 1 << 22)]:
        index = next(i for i in range(PAYLOAD, len(loop))
                     if loop[i] & 127 == opcode and
                     (opcode != 111 or bool(loop[i] >> 31) == (name == 'back')))
        yield name, loop, index, mask


def test(d, compiler):
    shutil.copytree(ROOT/'bootstrap', d/'bootstrap')
    for module in (ROOT/'FormLang').glob('*.form'):
        shutil.copyfile(module, d/module.name)
    shutil.copyfile(ROOT/'examples/double.form', d/'Double.form')
    (d/'Wide.form').write_text('L 0 1234567890123456789\n'
                              'theorem big : out0 = 1234567890123456789 by affine\n')
    # Signed low 12 bits, rounded upper carry, sparse shifts and XLEN wraparound.
    values = [0, 1, 2047, 2048, 2049, 4095, 4096, 6144, 0x7ffff7ff, 0x7ffff800]
    values.extend((1 << bits) + delta for bits in (31, 32, 48, 63)
                  for delta in (-2048, -1, 0, 1))
    values.extend([(1 << 64) - 2048, (1 << 64) - 1])
    (d/'Edges.form').write_text(
        ''.join(f'S L {j % 27} {value}\n' for j, value in enumerate(values)) +
        'L 0 1\ntheorem check : out0 = 1 by affine\n')
    sources = {}
    for source in ('Double.form', 'KernelReady.form', 'Wide.form', 'Edges.form'):
        run(d, compiler, '--kind', 'elf', source, source+'.elf')
        data = (d/(source+'.elf')).read_bytes()
        sources[struct.unpack(f'<{len(data)//4}I', data)] = source

    # Select by first filename character. No writes to checker state, ISA,
    # lengths or proofs. Only the packed output word differs from baseline.
    injection = ['ch = [70]', 'ch = [ch]']
    probes = {}
    for i, (name, words, index, mask) in enumerate(cases(*sources)):
        key = chr(ord('a')+i)
        source = key+'Fault.form'
        shutil.copyfile(d/sources[words], d/source)
        probes[source] = name
        injection.extend([f'if ch != {ord(key)} goto fault_{key}',
                          f'[{3700000+index}] = {words[index] ^ mask}', f'fault_{key}:'])
    module = d/'bootstrap/compile.form'
    text = module.read_text()
    label = '\nrv_check:\n'
    if text.count(label) != 1:
        raise ValueError('expected one rv_check label')
    module.write_text(text.replace(label, label+'\n'.join(injection)+'\n'))
    faulty = d/'faulty'
    run(d, compiler, '--rebuild', faulty.name)
    for source in sources.values():
        run(d, faulty, '--kind', 'elf', source, 'clean.elf')
        if (d/'clean.elf').read_bytes() != (d/(source+'.elf')).read_bytes():
            raise RuntimeError(f'{source}: control ELF changed')
    for source, name in probes.items():
        output = d/'old.elf'
        output.write_bytes(b'previous output')
        run(d, faulty, '--kind', 'elf', source, output.name, reject=True)
        if output.read_bytes() != b'previous output':
            raise RuntimeError(f'{name}: replaced previous output')
        print(f'rejected {name}, preserved previous output')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT/'form')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='rv64-link-') as tmp:
        test(Path(tmp), args.compiler.resolve())
