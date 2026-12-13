#!/usr/bin/env python3
"""Check the existing paired.elf snapshot, never rebuild or execute the kernel.

The ELF32 layout and two long-mode call sites are deliberately pinned. Python
checks ELF placement, Lean checks the extracted literal against the encoder.
This is not a general loader, proof of mode transition, or reachability test.
"""
from pathlib import Path
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[2]
ELF = ROOT / '.lake/serverless/paired.elf'
VA, OFF, SIZE = 0x100cb0, 0x1cb0, 100
CALLS = (0x10041b, 0x10051c)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def placement(data):
    def block(off, size):
        require(off + size <= len(data), 'truncated ELF')
        return data[off:off + size]

    def read(fmt, off):
        return struct.unpack_from('<' + fmt, data, off)

    def name(table, pos):
        end = table.find(b'\0', pos)
        require(end >= pos, 'invalid string offset')
        return table[pos:end]

    ident, kind, arch, ver, entry, ph, sh, _, eh, ps, pn, ss, sn, names = read('16sHH5I6H', 0)
    require(ident[:7] == b'\x7fELF\x01\x01\x01' and (kind, arch, ver, entry) == (2, 3, 1, 0x100010)
            and (eh, ps, ss) == (52, 32, 40) and names < sn, 'unexpected paired ELF header')
    block(sh, sn * ss)
    sections = [read('10I', sh + i * ss) for i in range(sn)]

    def strings(i):
        require(i < sn and sections[i][1] == 3, 'invalid string table')
        return block(*sections[i][4:6])

    labels = strings(names)
    text, = [i for i, s in enumerate(sections) if name(labels, s[0]) == b'.text']
    sec = sections[text]
    require(sec[1:6] == (1, 6, 0x100010, 0x1010, VA + SIZE - 0x100010), 'text placement')
    block(*sec[4:6])
    symtab, = [s for s in sections if s[1] == 2]
    require(symtab[9] == 16 and symtab[5] % 16 == 0, 'symbol table stride')
    labels = strings(symtab[6])
    block(*symtab[4:6])
    found = []
    for pos in range(symtab[4], symtab[4] + symtab[5], 16):
        label, *fields = read('IIIBBH', pos)
        if name(labels, label) == b'form_reset':
            found.append((pos, fields))
    require(len(found) == 1, 'missing or ambiguous form_reset')
    sym, fields = found[0]
    require(fields == [VA, SIZE, 0x12, 0, text], 'reset symbol placement')
    offset = sec[4] + VA - sec[3]
    require(offset == OFF, 'reset file offset')

    # No second PT_LOAD may overlay .text, including via zero fill or LMA.
    block(ph, pn * ps)
    owners = []
    for pos in range(ph, ph + pn * ps, ps):
        typ, file, v, p, filesz, memsz, flags, align = read('8I', pos)
        if typ != 1:
            continue
        block(file, filesz)
        require(filesz <= memsz and max(v, p) + memsz <= 2**32, 'bad load bounds')
        if any(a < VA + SIZE and sec[3] < a + memsz for a in (v, p)):
            require(v == p == 0x100000 and file == 0x1000 and flags == 5 and align == 4096
                    and VA + SIZE <= v + filesz and file + VA - v == offset, 'reset RX mapping')
            owners.append(pos)
    require(len(owners) == 1, 'missing or ambiguous text load')
    for pc in CALLS:
        op, delta = read('Bi', sec[4] + pc - sec[3])
        require(op == 0xe8 and pc + 5 + delta == VA, 'wrong reset call target')
    return bytes(block(offset, SIZE)), sym, owners[0], sh + text * ss


def prove(image):
    subprocess.run(['lake', 'build', 'FormLang.Backend.X64ResetBytes'], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL)
    source = '''import Lean
import FormLang.Backend.X64ResetBytes
open FormLang.Backend.X64.Scrub
private theorem extracted : (''' + str(list(image)) + ''' : List UInt8) = resetBytes := by rfl
open Lean in
run_meta do
  for n in #[``extracted, ``reset_encoded, ``reset_encodeAll, ``reset_decoded,
             ``reset_branches, ``linked_decode] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected dependency in {n}: {ax}"
'''
    subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=ROOT, input=source, text=True, check=True)


def main():
    data = ELF.read_bytes()
    image, sym, load, text = placement(data)
    prove(image)
    print(f'form_reset: {SIZE} verified bytes at {VA:#x}, file {OFF:#x}, RX, two rel32 calls')

    def check(candidate):
        actual, *_ = placement(candidate)
        require(actual == image, 'reset bytes')  # now kernel-checked above

    check(data)
    controls = [(OFF + i, 'reset bytes') for i in range(SIZE)]
    controls += [(sym + i, 'reset symbol placement') for i in (4, 8, 12, 14)]
    controls += [(load + i, 'reset RX mapping') for i in (4, 8, 12, 24)]
    controls += [(text + 16, 'text placement')]
    controls += [(OFF + pc - VA + i, 'wrong reset call target') for pc in CALLS for i in (0, 1)]
    for off, reason in controls:
        mutant = bytearray(data)
        mutant[off] ^= 1
        try:
            check(mutant)
        except ValueError as err:
            if str(err) != reason:
                raise
        else:
            raise RuntimeError(f'accepted mutation at file offset {off:#x}')
    print(f'Rejected {len(controls)} in-memory mutations (all byte positions, symbol, load, text, calls)')


if __name__ == '__main__':
    main()
