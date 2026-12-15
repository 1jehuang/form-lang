#!/usr/bin/env python3
"""Differentially check the Form register assembler on real RV64 guests."""
import importlib
import os
from pathlib import Path
import struct
import tempfile

import form_registers
from rv64_guest import halted

native = importlib.import_module('native-build')
ROOT = Path(__file__).resolve().parents[1]
LIMIT = 131072


def normalize(text):
    return b'\n'.join(line for raw in text.splitlines() if (line := raw.partition(b'#')[0].strip()))


def oracle(text):
    return form_registers.lower(normalize(text).split(b'\n'))


def compile_elf(block):
    return native.compile_bytes(block, ROOT/'bootstrap/native.elf', 'elf')[0]


def run(image, text):
    with tempfile.TemporaryDirectory(dir=image.parent) as directory:
        tmp = Path(directory)
        # Poison the count so a missing rejection store cannot pass by default.
        frame = bytearray(8 * (len(text) + 2))
        frame[:8] = b'\xff' * 8
        frame[8:-8:8] = text
        snapshot = tmp/'text'
        snapshot.write_bytes(frame)
        base = native.address(524287)
        loaders = ['-device', f'loader,file={snapshot},addr={base},force-raw=on']
        with halted(image, tmp, loaders, expected_input=(base, frame)) as dump:
            count, = struct.unpack('<Q', dump(base, 8, 'count'))
            if not count:
                return b''
            if count > LIMIT:
                raise AssertionError(f'invalid output count: {count}')
            data = dump(native.address(1048576), count * 8, 'assembly')
            # Compare whole words, not just their low bytes.
            return bytes(word for word, in struct.iter_unpack('<Q', data))


def main(tmp):
    assembler = (ROOT/'bootstrap/registers.form').read_bytes()
    assembly = (ROOT/'bootstrap/registers-seed.form').read_bytes()
    if assembly != oracle(assembler):
        raise AssertionError('checked-in Sys seed differs from oracle')
    image = tmp/'registers.elf'
    seed = compile_elf(assembly)
    image.write_bytes(seed)

    def exact(text):
        expected = oracle(text)
        actual = run(image, text)
        if actual != expected:
            pos = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                       min(len(actual), len(expected)))
            raise AssertionError(f'{text[:70]!r} at {pos}: got {actual[pos:pos+60]!r}, '
                                 f'expected {expected[pos:pos+60]!r}')
        return actual

    exact(normalize(assembler))
    rebuilt = compile_elf(exact(assembler))
    if rebuilt != seed:
        raise AssertionError('native register assembler did not reproduce its ELF')
    image.write_bytes(rebuilt)
    exact(assembler)
    term = (ROOT/'bootstrap/term.form').read_bytes()
    exact(normalize(term))
    exact(term)
    print('PASS: raw and normalized assembler self-lowering, ELF reproduction and term.form')

    for newline in (b'\n', b'\r\n', b'\r'):
        text = newline.join((b'', b'  # heading', b'\tregisters x y# names', b' \t',
                             b'  start:\t # label', b'\vx = 1# ignored ] = 2', b'',
                             b'\tif x != y goto start\f '))
        exact(text)
        exact(text + b'# inline comment at EOF')
        exact(text + newline + b'# last comment' + newline)

    header = b'registers x y\n'
    full = b'registers ' + b' '.join(b'r%d' % i for i in range(26)) + b'\n'
    nested = b'[' * 16 + b'x' + b']' * 16
    if exact(header + b'x=x') != b'A 2\n0 2 0 0\n1 0 0 2':
        raise AssertionError('self-copy must write zero to r2 then add it to r0')
    exact(header + b'x=x+[x+[y-1]]+y\n[x+1]=[y+2]+x\ny=3+4\ny=3+4')
    exact(header + b'x=x\ny=x\nx = [x + [y-1]] - 2 + y\n[x+[4]] = [x] + [y+7]')
    exact(header + b'x=' + nested + b'\n[' + nested + b']=1')
    exact(header + b'x=00000000000000000000\ny=18446744073709551615\nx=10000000000000000000')
    exact(full + b'r0=r1\nr2=r0+r1-r0\nr3=[[[r2]]]\n[r1+1]=r3\nif r0<r1 goto end\nend:')
    exact(b'registers\t_ _2 X x X_2\n_\t= _2 + X\nX_2=x\nif:\ngoto goto\ngoto:\n'
          b'if\t_!=0\tgoto\tif\ngoto registers\nregisters:\nx:\ngoto x')
    exact(header + b'begin:\n' + b'\n'.join(
        b'if [x+1]' + op + b'y-2 goto begin' for op in (b'<', b'>', b'<=', b'>=', b'==', b'!=')))
    exact(header + b'goto far\nnear:\n' + b'x=0\n' * 1100 + b'far:\nif x==0 goto near')

    invalid = (
        b'registers\nx=1', b'registers x x\nx=1', b'registers 1x\n1x=1',
        b'registers x if\nx=1', b'registers goto x\nx=1', b'registers x registers\nx=1',
        full[:-1] + b' r26\nr0=1', full + b'r0=1+2', full + b'[r0+1]=2',
        full + b'if r0==r1 goto e\ne:', full + b'if r0<1 goto e\ne:',
        b'registers x', header + b'L:', header + b'goto absent',
        header + b'x=[' + nested + b']', header + b'x=18446744073709551616',
        header + b'y=99999999999999999999', header + b'x=000000000000000000000',
        b'  # no program\r\n\t', header + b'  x=1 junk # comment\r\n',
        header + b'x=1# comment\r  junk', header + b'x=1\r + 2',
        header + b'x = # incomplete\r\n  1', header + b'x=1\n  x : # bad label',
        header + b'x:\r  goto x junk # bad jump',
    )
    # Keep x defined as a label as well as a register. A malformed branch
    # must fail on its syntax, not merely because its destination is missing.
    invalid += tuple(header + b'x:\nx=1\n' + bad for bad in (
        b'L:\nL:', b'y :', b'1x:', b'goto x y', b'goto', b'x=missing', b'missing=0',
        b'[x=1', b'[x]]=1', b'[] = x', b'x=[y', b'x=y]', b'x=[y] [x]', b'x=',
        b'x=1y', b'x=x+2-', b'x=-1', b'x=1*2', b'x=y+\x01', b'x==y',
        b'if', b'if x=y goto x', b'if x ! = y goto x', b'if x < = y goto x',
        b'if[x]<1 goto x', b'if x>1goto x', b'if x>y goto x junk', b'if x<y goto z',
    ))
    for text in invalid:
        try:
            oracle(text)
        except ValueError:
            pass
        else:
            raise AssertionError(f'oracle accepted negative control: {text!r}')
        if run(image, text):
            raise AssertionError(f'guest accepted negative control: {text!r}')
    print(f'PASS: register, expression, comparison and label controls ({len(invalid)} rejections)')

    # Input and output caps belong to the guest protocol, not lower().
    prefix = header + b'x=1\n'
    longest = prefix + b'L' * (LIMIT - len(prefix) - 1) + b':'
    exact(longest)
    commented = prefix + b'#' + b'x' * (LIMIT - len(prefix) - 1)
    exact(commented)
    largest = header + b'x=10' + b'\nx=0' * 16382
    if len(exact(largest)) != LIMIT:
        raise AssertionError('expected exact-fit assembly')
    for text in (b'', b'other x\nx=1', b'registers x\nx=\xff', longest[:-1] + b'L:',
                 commented + b'x', prefix + b'#\xff',
                 largest.replace(b'x=10', b'x=100'), largest + b'\nx=0'):
        if run(image, text):
            raise AssertionError(f'guest accepted invalid span or frame: {text[:60]!r}')
    print('PASS: exact-fit and overflowing named source and Sys assembly spans')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        main(Path(work).resolve())
