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


def cases(double, loop, wide):
    # ELF64 program header at byte 64, p_filesz at +32. Payload offsets
    # below refer to these specific fixtures, not arbitrary RV64 programs.
    if (double[24] != len(double)*4 - 4096 or double[-1] != 0x73 or
            double[PAYLOAD] & 127 != 0x33 or double[PAYLOAD+2] & 127 != 0x13 or
            len(wide) <= PAYLOAD+2):
        raise ValueError('unexpected ELF layout or literal recipe')
    yield 'magic', double, 0, 1
    yield 'filesz', double, 24, 4
    yield 'opcode', double, PAYLOAD, 0x20
    yield 'destination', double, PAYLOAD, 1 << 7
    yield 'immediate', double, PAYLOAD+2, 1 << 20
    yield 'ecall', double, len(double)-1, 1 << 20
    yield 'wide', wide, len(wide)-2, 1 << 20
    for name, opcode, mask in [('load', 3, 1 << 15), ('store', 35, 1 << 20),
                               ('branch', 99, 1 << 9), ('back', 111, 1 << 22)]:
        index = next(i for i in range(PAYLOAD, len(loop))
                     if loop[i] & 127 == opcode and (name != 'back' or loop[i] >> 31))
        yield name, loop, index, mask


def test(d, compiler):
    shutil.copytree(ROOT/'bootstrap', d/'bootstrap')
    for module in (ROOT/'FormLang').glob('*.form'):
        shutil.copyfile(module, d/module.name)
    shutil.copyfile(ROOT/'examples/double.form', d/'Double.form')
    (d/'Wide.form').write_text('L 0 1234567890123456789\n'
                              'theorem big : out0 = 1234567890123456789 by affine\n')
    sources = {}
    for source in ('Double.form', 'KernelReady.form', 'Wide.form'):
        run(d, compiler, source, source+'.elf')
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
        run(d, faulty, source, 'clean.elf')
        if (d/'clean.elf').read_bytes() != (d/(source+'.elf')).read_bytes():
            raise RuntimeError(f'{source}: control ELF changed')
    for source, name in probes.items():
        output = d/'old.elf'
        output.write_bytes(b'previous output')
        run(d, faulty, source, output.name, reject=True)
        if output.read_bytes() != b'previous output':
            raise RuntimeError(f'{name}: replaced previous output')
        print(f'rejected {name}, preserved previous output')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT/'form')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='rv64-link-') as tmp:
        test(Path(tmp), args.compiler.resolve())
