#!/usr/bin/env python3
"""Mutation controls for the reconstructed Linux image. Mutants are inert data."""
from pathlib import Path
import runpy
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
gate = runpy.run_path(str(ROOT / 'scripts/check-linux-image.py'))
observe, prove = gate['observe'], gate['prove']


def reject(message, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        if message not in str(exc):
            raise AssertionError(f'expected {message!r}, got {exc!r}') from exc
    else:
        raise AssertionError(f'accepted mutant: {message}')


def flip(data, offset):
    trial = bytearray(data)
    trial[offset] ^= 1
    return trial


def main(path):
    image = path.read_bytes()
    tape = Path(str(path) + '.isa').read_bytes()
    table = (ROOT / 'bootstrap/host.txt').read_bytes()
    if image != (ROOT / 'form').read_bytes():
        raise AssertionError('expected the rebuilt host from this checkout')
    templates, count = observe(image, tape, table)

    # Independently locate real examples, including a late row so accepting
    # a single representative per shape cannot satisfy the test.
    starts = struct.unpack_from('<64Q', image, 2048)
    pos = 0
    first, branches = {}, []
    for module in range(7, 64):
        ident, size = struct.unpack_from('<QQ', tape, pos)
        if ident != module:
            raise AssertionError('unexpected module order')
        pos += 16
        for pc in range(size // 4):
            op, = struct.unpack_from('<Q', tape, pos)
            offset = starts[module] - 0x400000 + pc * 40
            first.setdefault((op, module >= 20), (offset, pos))
            if op == 6:
                branches.append(offset)
            pos += 32
    if len(branches) < 2 or count <= len(first):
        raise AssertionError('not the full bootstrap')

    def offset(op, host=False):
        return first[op, host][0]

    # A self edge is -20, not a zero patch. A forward jump can land on
    # the return cell; a noncanonical negative zero must be rejected.
    operands = gate['operands']
    for sign, mag, want in [(0, 0, -20), (0, 1, 20), (1, 1, -60)]:
        kind, fields = operands((7, sign, mag, 0), False, 2600, 1, 2)
        if (kind, fields) != ('Jmp', {'rel': want}):
            raise AssertionError('bad relative branch origin')
    reject('invalid branch direction', operands, (6, 0, 1, 0), False, 2600, 1, 2)
    reject('branch outside module', operands, (7, 0, 2, 0), False, 2600, 1, 2)
    reject('branch outside module', operands, (7, 1, 2, 0), False, 2600, 1, 2)
    reject('invalid register', operands, (1, 0, 27, 0), False, 2600, 1, 2)
    reject('load extent', observe, flip(image, 96), tape, table)
    reject('runtime prefix', observe, flip(image, 384), tape, table)
    reject('reserved module', observe, flip(image, 2048), tape, table)
    reject('module 7 entry', observe, flip(image, 2048 + 7 * 8), tape, table)
    reject('module 7 return', observe, flip(image, starts[8] - 0x400000 - 8), tape, table)
    reject('module 7 in ISA', observe, image, flip(tape, 8), table)
    reject('ISA record', observe, image, flip(tape, first[0, False][1] + 24), table)
    reject('resource bytes', observe, image, tape + bytes(8), table)
    reject('resource bytes', observe, flip(image, -1), tape, table)
    reject('resource bytes', observe, image, tape, flip(table, 1))
    reject('inconsistent Bz slot', observe, flip(image, branches[-1] + 39), tape, table)
    for field, at in [
        ('Li literal', offset(0) + 15), ('Li a', offset(0) + 23),
        ('Add b', offset(1) + 3), ('Add c', offset(1) + 7),
        ('Sub a', offset(2) + 23), ('Load a', offset(3) + 27),
        ('Load bad', offset(3) + 16), ('Store bad', offset(4) + 19),
        ('Host call', offset(4, True) + 32), ('Host bad', offset(4, True) + 16),
        ('Jmp rel', offset(7) + 16), ('Bz rel', branches[0] + 19),
    ]:
        reject('wrong ' + field + ' field', observe, flip(image, at), tape, table)

    # All BZ instances change together: JZ becomes JNZ. Every variable
    # lane, slot extent and source record remains valid. Only Form should
    # reject the observed instruction, at the actual taken-branch theorem.
    changed = bytearray(image)
    for at in branches:
        if image[at+14:at+16] != b'\x0f\x84':
            raise AssertionError('missing JZ')
        changed[at+15] = 0x85
    wrong, rows = observe(changed, tape, table)
    if count != rows or templates['Bz'] == wrong['Bz']:
        raise AssertionError('did not quote changed branch')
    reject('seenRunBz failed type checking', prove, ROOT, wrong)

    # Equal slot lengths cannot vouch for the NOPs. Make the same change
    # to the final NOP of every literal and ask the execution proof again.
    wrong = templates.copy()
    wrong['Li'] = flip(wrong['Li'], -1)
    reject('seenRunLi failed type checking', prove, ROOT, wrong)
    print('PASS Linux host: layout, ISA, operands, padding and uniform JNZ drift rejected')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: test-linux-image.py REBUILT-HOST')
    main(Path(sys.argv[1]))
