"""Reference reset.o without Lean: the proved form_reset text in an elfObj wrapper.

The text is resetBytes from FormLang/X64ResetBytesData.form, which Form proves
is the encoder image of scReset (reset_encoded in X64ResetBytes.form). The wrapper follows elfObj in
the legacy FormLang/Backend/X64.lean with an empty fixup table. The Form
compiler's own reset.o must equal this byte for byte (scripts/form_objects.py).
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'FormLang' / 'X64ResetBytesData.form'


def reset_bytes(text=None):
    """Values of the N literals in def resetBytes, in order."""
    text = SOURCE.read_text(encoding='ascii') if text is None else text
    m = re.search(r'^def resetBytes : Bytes := (.*)$', text, re.M)
    if not m:
        raise ValueError('missing def resetBytes')
    body = m.group(1)
    out = []
    for item in body.split('(bscons ')[1:]:
        digits = []
        for tok in re.findall(r'n[01]|nz', item):
            if tok == 'nz':
                break
            digits.append(int(tok[1]))
        out.append(sum(b << i for i, b in enumerate(digits)))
    if not body.rstrip(')').endswith('bsnil') or len(out) != 100 or any(v > 255 for v in out):
        raise ValueError('unexpected resetBytes literal')
    return bytes(out)


def le(n, w):
    return n.to_bytes(w, 'little')


def pad8(b):
    return b + bytes((8 - len(b) % 8) % 8)


def shdr(name, typ, flags, addr, off, size, link, info, align, entsize):
    return (le(name, 4) + le(typ, 4) + le(flags, 8) + le(addr, 8) + le(off, 8) + le(size, 8)
            + le(link, 4) + le(info, 4) + le(align, 8) + le(entsize, 8))


def elf_obj(sym, code):
    text = pad8(code)
    strtab = b'\0' + sym.encode() + b'\0'
    names = ['', '.text', '__ex_table', '.rela__ex_table', '.symtab', '.strtab', '.shstrtab', '.note.GNU-stack']
    shstr = b''.join(s.encode() + b'\0' for s in names)

    def off(k):
        return sum(len(s) + 1 for s in names[:k])

    symtab = (bytes(24) + le(0, 4) + bytes([3, 0]) + le(1, 2) + le(0, 8) + le(0, 8)
              + le(1, 4) + bytes([0x12, 0]) + le(1, 2) + le(0, 8) + le(len(code), 8))
    o_text = 64
    o_ex = o_text + len(text)
    o_rela = o_ex
    o_sym = o_rela
    o_str = o_sym + len(symtab)
    o_shs = o_str + len(strtab)
    body = pad8(text + symtab + strtab + shstr)
    o_sh = 64 + len(body)
    hdr = (bytes([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]) + le(0, 8) + le(1, 2) + le(0x3E, 2) + le(1, 4)
           + le(0, 8) + le(0, 8) + le(o_sh, 8) + le(0, 4) + le(64, 2) + le(0, 2) + le(0, 2)
           + le(64, 2) + le(8, 2) + le(6, 2))
    shs = (shdr(0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
           + shdr(off(1), 1, 6, 0, o_text, len(code), 0, 0, 16, 0)
           + shdr(off(2), 1, 2, 0, o_ex, 0, 0, 0, 4, 12)
           + shdr(off(3), 4, 0x40, 0, o_rela, 0, 4, 2, 8, 24)
           + shdr(off(4), 2, 0, 0, o_sym, len(symtab), 5, 2, 8, 24)
           + shdr(off(5), 3, 0, 0, o_str, len(strtab), 0, 0, 1, 0)
           + shdr(off(6), 3, 0, 0, o_shs, len(shstr), 0, 0, 1, 0)
           + shdr(off(7), 1, 0, 0, o_sh, 0, 0, 0, 1, 0))
    return hdr + body + shs


def reset_object():
    return elf_obj('form_reset', reset_bytes())
