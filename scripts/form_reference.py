"""Shared helpers for fixture references evaluated in Form (no Lean).

ev() normalizes one Form term with ./form --eval. Python only converts the
printed numerals: BL images (little-endian binary words), unary NList
instruction rows from kaEncB, and kpoObj relocatables (FormLang/KProcessObj.form).
"""
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / 'kadmission'))
from reference import byte_list, bytes_term, copy_sources, numeral_lsb, parse  # noqa: E402,F401

ROOT = Path(__file__).resolve().parents[1]
TOKEN = re.compile(r'[A-Za-z0-9_]+')


def nat(n: int) -> str:
    return f'(val {numeral_lsb(n)})'


def ev(tmp: str, imports: tuple[str, ...], name: str, body: str, ty: str) -> str:
    src = Path(tmp) / f'{name}.form'
    head = ''.join(f'import {m}\n' for m in imports)
    src.write_text(f'{head}def kxTerm : {ty} := {body}\n', encoding='ascii')
    res = subprocess.run([str(ROOT / 'form'), '--eval', str(src), 'kxTerm'], capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        sys.exit(f'{name}: {res.stdout}{res.stderr}')
    return res.stdout


def words(text: str) -> list[int]:
    """(blcons N ... blnil) with N little-endian n0/n1/nz."""
    out, bits = [], None
    for tok in TOKEN.findall(text):
        if tok == 'blcons':
            bits = []
        elif tok in ('n0', 'n1'):
            bits.append(tok == 'n1')
        elif tok == 'nz':
            out.append(sum(1 << i for i, b in enumerate(bits) if b))
        elif tok != 'blnil':
            sys.exit(f'unexpected {tok}')
    return out


def unary_list(text: str) -> list[int]:
    """(cons (succ ... zero) ... nil)."""
    out, n = [], None
    for tok in TOKEN.findall(text):
        if tok == 'cons':
            n = 0
        elif tok == 'succ':
            n += 1
        elif tok == 'zero':
            out.append(n)
        elif tok != 'nil':
            sys.exit(f'unexpected {tok}')
    return out


def to_bytes(ws: list[int]) -> bytes:
    if any(w >= 1 << 64 for w in ws):
        sys.exit('ISA word exceeds 64 bits')
    return b''.join(w.to_bytes(8, 'little') for w in ws)


def bl_term(data: bytes) -> str:
    ws = [int.from_bytes(data[i:i + 8], 'little') for i in range(0, len(data), 8)]
    return ''.join(f'(blcons {numeral_lsb(w)} ' for w in ws) + 'blnil' + ')' * len(ws)


def row(tmp: str, imports: tuple[str, ...], name: str, basic: str) -> bytes:
    """Form encoding of one Basic instruction: one 32-byte ISA row."""
    data = to_bytes(unary_list(ev(tmp, imports, name, f'kaEncB ({basic})', 'NList')))
    if len(data) != 32:
        sys.exit(f'{name}: expected one ISA row')
    return data


def swap_rows(image: bytes, old: bytes, new: bytes, name: str) -> bytes:
    """Replace every aligned occurrence of one instruction row, like a Lean List.map."""
    if old == new:
        sys.exit(f'{name}: identical rows')
    hits = [i for i in range(0, len(image), 32) if image[i:i + 32] == old]
    if not hits:
        sys.exit(f'{name}: instruction absent')
    out = bytearray(image)
    for i in hits:
        out[i:i + 32] = new
    return bytes(out)


def obj(tmp: str, imports: tuple[str, ...], sym: str, img: str, gp: int) -> bytes:
    """kpoObj sym img gp: objOfImg with prologue X64.pro gp."""
    body = f'kpoObj {bytes_term(sym.encode())} {img} {numeral_lsb(gp)}'
    head, tail = parse(ev(tmp, imports, f'Ko_{sym}', body, 'BR'))
    if head != 'brok':
        sys.exit(f'{sym}: object writer failed')
    return byte_list(tail)
