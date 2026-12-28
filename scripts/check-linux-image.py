#!/usr/bin/env python3
"""Bind all fixed-width Linux host slots to the same rebuild's ISA and Form proofs.

The adapter checks the ELF envelope, row placement and each variable field.
For each opcode/mode, all other bytes must agree. Form checks those *observed*
bytes parametrically, including the padding. Never execute a supplied image.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE, TABLE, START, STRIDE = 0x400000, 0x800, 0xa00, 40
PAIR = struct.Struct('<QQ')
ROW = struct.Struct('<4Q')
# The loader, entry, dispatch and return machinery are not covered by the
# slot theorem. Pin the unchanged prefix except for four checked fields.
PREFIX = '1ab4c5d4631f949b2ada7a1a8bbad7aa5eff517aa694c29409be3fddd080d40a'

# Name and position of each variable lane. The same partition drives both
# readback and quotation. No bytes in a lane are ignored during readback.
SHAPES = {
    'Li':    ('a v',     {8: 'literal', 23: 'a'}),
    'Add':   ('a b c',   {3: 'b', 7: 'c', 15: 'a'}),
    'Sub':   ('a b c',   {3: 'b', 7: 'c', 23: 'a'}),
    'Load':  ('a b bad', {3: 'b', 16: 'bad', 27: 'a'}),
    'Store': ('a b bad', {3: 'a', 7: 'b', 16: 'bad'}),
    'Host':  ('a b bad call', {3: 'a', 7: 'b', 16: 'bad', 32: 'call'}),
    'Fence': ('', {}),
    'Bz':    ('a u v',   {3: 'a', 16: 'rel'}),
    'Jmp':   ('u v',     {16: 'rel'}),
}
FIELDS = {
    'a': (1, 'lByte a'), 'b': (1, 'lByte b'), 'c': (1, 'lByte c'),
    'literal': (8, 'lField w8 v zeroN'), 'bad': (4, 'lField w4 zeroN bad'),
    'call': (4, 'lField w4 zeroN call'), 'rel': (4, 'lField w4 u v'),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def home(reg):
    require(reg < 27, 'invalid register')
    return (8 * reg - 96) % 256


def operands(row, host, ip, pc, length):
    op, a, b, c = row
    if op == 0 and not c:
        return 'Li', dict(a=home(a), literal=b)
    if op in (1, 2):
        return ('Add' if op == 1 else 'Sub'), dict(a=home(a), b=home(b), c=home(c))
    if op in (3, 4) and not c:
        fields = dict(a=home(a), b=home(b), bad=365 - (ip + 20))
        if op == 3:
            return 'Load', fields
        if host:
            fields['call'] = 384 - (ip + 36)
            return 'Host', fields
        return 'Store', fields
    if op == 5 and not (a or b or c):
        return 'Fence', {}
    if op == 6 or (op == 7 and not c):
        sign, mag = (b, c) if op == 6 else (a, b)
        require(sign in (0, 1) and not (sign and not mag), 'invalid branch direction')
        target = pc - mag if sign else pc + mag
        require(0 <= target <= length, 'branch outside module')
        rel = STRIDE * (target - pc) - 20
        if op == 6:
            return 'Bz', dict(a=home(a), rel=rel)
        return 'Jmp', dict(rel=rel)
    raise ValueError('invalid ISA record')


def observe(elf, bundle, resources):
    require(START <= len(elf) <= 800000 * 8, 'bad ELF extent')
    require(len(bundle) <= 598016 * 8 and len(bundle) % 8 == 0, 'bad bundle extent')
    prefix = bytearray(elf[:TABLE])
    require(PAIR.unpack_from(prefix, 96) == (len(elf), len(elf)), 'wrong load extent')
    data, size = PAIR.unpack_from(prefix, 1024)
    prefix[96:112] = prefix[1024:1040] = bytes(16)
    require(sha256(prefix).hexdigest() == PREFIX, 'changed runtime prefix')
    entries = struct.unpack_from('<64Q', elf, TABLE)
    require(not any(entries[:7]), 'reserved module present')
    pos, ip, total = 0, START, 0
    templates = {}
    for ident in range(7, 64):
        require(pos + PAIR.size <= len(bundle), 'missing module')
        slot, count = PAIR.unpack_from(bundle, pos)
        pos += PAIR.size
        end = pos + 8 * count
        require(slot == ident and 0 < count <= 524288 and not count % 4 and end <= len(bundle),
                f'bad module {ident} in ISA bundle')
        require(entries[ident] == BASE + ip, f'wrong module {ident} entry')
        require(ip + STRIDE * (count // 4) + 8 <= len(elf), f'truncated module {ident}')
        for pc, row in enumerate(ROW.iter_unpack(memoryview(bundle)[pos:end])):
            try:
                kind, values = operands(row, ident >= 20, ip, pc, count // 4)
                raw = bytearray(elf[ip:ip + STRIDE])
                for offset, name in SHAPES[kind][1].items():
                    width, _ = FIELDS[name]
                    lane = slice(offset, offset + width)
                    actual = int.from_bytes(raw[lane], 'little', signed=width == 4)
                    require(actual == values[name], f'wrong {kind} {name} field')
                    raw[lane] = bytes(width)
                require(templates.setdefault(kind, raw) == raw, f'inconsistent {kind} slot')
            except ValueError as exc:
                raise ValueError(f'module {ident}, row {pc}, file offset {ip:#x}: {exc}') from exc
            ip += STRIDE
            total += 1
        require(elf[ip:ip + 8] == b'\xc3' + bytes(7), f'wrong module {ident} return')
        ip += 8
        pos = end
    require(templates.keys() == SHAPES.keys(), 'missing host slot shape')
    require(0 < size == len(resources) <= 49999 and data == BASE + ip, 'bad resource metadata')
    require(resources.isascii() and b'\0' not in resources, 'invalid resource text')
    require(pos + PAIR.size <= len(bundle) and PAIR.unpack_from(bundle, pos) == (0, size),
            'bad resource record')
    wide = struct.pack(f'<{size}Q', *resources)
    require(elf[ip:] == wide == bundle[pos + PAIR.size:], 'wrong resource bytes or trailing data')
    return templates, total


# Expand the observed nibbles directly, independent of the named ebXX
# constants of the emitter proofs. Even a previously unused byte is a
# well-formed negative witness, not a reference to an unknown declaration.
DIGITS = ('zeroN', 'w1', 'w2', 'w3', 'w4', 'w5', 'w6', 'w7', 'w8', 'w9',
          'rv10', 'rv11', 'rv12', 'rv13', '(succN rv13)', 'rv15')


def quote(templates):
    yield 'import EmitLinuxModule'
    yield 'import EmitLinuxEvents'
    for kind, (params, holes) in SHAPES.items():
        raw = templates[kind]
        parts = []
        i = 0
        while i < STRIDE:
            if i in holes:
                width, term = FIELDS[holes[i]]
            else:
                hi, lo = divmod(raw[i], 16)
                width, term = 1, f'lByte (addN (timesI {DIGITS[hi]} l16) {DIGITS[lo]})'
            parts.append(term)
            i += width
        binders = f' ({params} : Count)' if params else ''
        yield f'def seen{kind}{binders} : LBytes :='
        yield '  ' + ' ('.join(parts) + ' lNil' + ')' * (len(parts) - 1)


def prove(root, templates):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        for src in (root / 'FormLang').glob('*.form'):
            shutil.copyfile(src, work / src.name)
        (work / 'LinuxObserved.form').write_text('\n'.join(quote(templates)) + '\n')
        shutil.copyfile(ROOT / 'scripts/LinuxImage.form', work / 'LinuxImage.form')
        result = subprocess.run([root / 'form', '--check', 'LinuxImage.form'], cwd=work,
                                env={}, text=True, capture_output=True, timeout=240)
        if result.returncode or result.stderr:
            raise ValueError(f'Form refused host image: {(result.stdout + result.stderr)[-500:]}')
        lines = result.stdout.splitlines()
        claims = ['emit_linux_module', 'emit_dispatch', 'emit_load_trap', 'emit_host_trap',
                  'emit_store_trap', 'seenLoadTrap', 'seenStoreTrap', 'seenHostTrap',
                  'seenDispatch', 'seenFall']
        for kind in SHAPES:
            claims.extend(['e_pack_' + kind, 'seenRun' + kind])
        require(all(re.fullmatch(r'checked [^ ]+ by term', line) for line in lines),
                'unexpected proof receipt')
        for claim in claims:
            require(lines.count(f'checked {claim} by term') == 1, f'missing proof: {claim}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', type=Path, help='--rebuild output, with adjacent .isa')
    parser.add_argument('--root', type=Path, default=ROOT, help='trusted checkout or extracted kit')
    args = parser.parse_args()
    root = args.root.resolve()
    elf = args.image.read_bytes()
    pin = sha256(elf).hexdigest() + '  form\n'
    require((root / 'bootstrap/form.sha256').read_bytes() == pin.encode() and
            (root / 'form').read_bytes() == elf, 'not the pinned host')
    templates, count = observe(elf, Path(str(args.image) + '.isa').read_bytes(),
                               (root / 'bootstrap/host.txt').read_bytes())
    prove(root, templates)
    print(f'Linux host: {count} slots, {len(templates)} Form-checked byte templates, 57 modules')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        raise SystemExit(f'check-linux-image: {exc}')
