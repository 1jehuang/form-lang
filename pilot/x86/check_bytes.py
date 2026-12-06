#!/usr/bin/env python3
"""Certify a complete function symbol in a linked x86-64 Linux ELF, not a .o.

Usage: python3 pilot/x86/check_bytes.py ELF [form_copy]  (or --self-test)
The ELF metadata and the model-to-hardware interpretation are trust boundaries.
"""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PROOF = ROOT / 'FormLang/FramePilot.lean'


def require(ok, why):
    if not ok:
        raise ValueError(why)


def extract(data, name, expected_size=8):
    def block(pos, size):
        require(0 <= pos <= len(data) - size, 'extent outside file')
        return data[pos:pos + size]

    def fields(fmt, pos):
        typ = struct.Struct('<' + fmt)
        return typ.unpack(block(pos, typ.size))

    ident, kind, mach, ver, _, ph, sh, _, ehsize, psz, pn, ssz, sn, _ = fields('16sHHIQQQIHHHHHH', 0)
    require(ident[:7] == b'\x7fELF\x02\x01\x01' and kind in (2, 3) and mach == 62 and ver == 1,
            'expected linked little-endian x86-64 ELF64')
    require((ehsize, psz, ssz) == (64, 56, 64), 'unsupported ELF header sizes')
    sections = [fields('IIQQQQIIQQ', sh + i*ssz) for i in range(sn)]
    segments = [fields('IIQQQQQQ', ph + i*psz) for i in range(pn)]
    found = set()
    for _, typ, _, _, off, size, link, _, _, stride in sections:
        if typ not in (2, 11):  # SHT_SYMTAB, SHT_DYNSYM
            continue
        require(stride == 24 and size % stride == 0 and link < sn and sections[link][1] == 3,
                'invalid ELF symbol table')
        strings = block(*sections[link][4:6])
        block(off, size)
        for pos in range(off, off + size, stride):
            idx, info, _, sec, addr, n = fields('IBBHQQ', pos)
            if not strings.startswith(name.encode() + b'\0', idx) or sec == 0:
                continue
            require(info & 15 == 2 and sec < sn, 'expected a defined STT_FUNC')
            _, stype, flags, base, fileoff, length, *_ = sections[sec]
            require(stype == 1 and flags & 6 == 6 and base <= addr and addr+n <= base+length,
                    'function extent outside executable section')
            start = fileoff + addr-base
            loads = [(pflags, poff + addr-va) for pt, pflags, poff, va, _, filesz, _, _ in segments
                     if pt == 1 and va <= addr and addr+n <= va+filesz]
            require(len(loads) == 1 and loads[0][0] & 1 and loads[0][1] == start,
                    'extent not mapped by matching executable PT_LOAD')
            require(n > 0, 'empty symbol extent')
            if expected_size is not None:
                require(n == expected_size, 'unexpected symbol extent (expected complete eight-byte symbol extent)' if expected_size == 8 else 'unexpected symbol extent')
            found.add((addr, start, n))
    require(len(found) == 1, 'missing or ambiguous function symbol')
    _, start, n = found.pop()
    return block(start, n)


def check(path, symbol):
    code = extract(path.read_bytes(), symbol)
    literal = ','.join(map(str, code))
    # Elaborate the proof and its premise together; never trust a stale .olean
    # or a second Python copy of the instruction whitelist.
    witness = f'\nexample : ([{literal}] : List UInt8) = FormLang.FramePilot.certifiedBytes := by decide\n'
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'LinkedFrame.lean'
        source.write_text(PROOF.read_text() + witness)
        result = subprocess.run(['lake', 'env', 'lean', str(source)], cwd=ROOT, capture_output=True, text=True)
        require(result.returncode == 0, f'Lean rejected {symbol} ({code.hex(" ")}):\n{result.stdout}{result.stderr}')
    print(f'certified {symbol}: {code.hex(" ")} ({len(code)} bytes)')


def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        asm, elf = Path(tmp) / 'test.s', Path(tmp) / 'test'
        for count, suffix in [(4096, ''), (4097, ''), (4096, 'nop')]:
            asm.write_text(f'.text\n.globl form_copy\n.type form_copy,@function\nform_copy:\n'
                           f'mov ${count}, %ecx\nrep movsb\nret\n{suffix}\n.size form_copy, .-form_copy\n')
            subprocess.run(['cc', '-nostdlib', '-no-pie', '-Wl,-e,form_copy', asm, '-o', elf], check=True)
            try:
                check(elf, 'form_copy')
            except ValueError as exc:
                expected = 'Lean rejected' if count == 4097 else 'eight-byte symbol extent' if suffix else None
                if not expected or expected not in str(exc):
                    raise
            else:
                require(count == 4096 and not suffix, 'mutation unexpectedly accepted')
    print('self-test passed: rejected 4097 and trailing instruction')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf', type=Path, nargs='?')
    p.add_argument('symbol', choices=['form_copy'], default='form_copy', nargs='?')
    p.add_argument('--self-test', action='store_true')
    args = p.parse_args()
    try:
        if args.self_test:
            self_test()
        elif args.elf:
            check(args.elf, args.symbol)
        else:
            p.error('provide the linked ELF or --self-test')
    except (ValueError, OSError) as error:
        p.exit(1, f'certificate failed: {error}\n')
