"""Form-evaluated reference images and relocatables for the standalone K* gates.

Replaces the legacy Lean emitters scripts/{kclone,kstore,kowned}/*.lean
(`Backend.X64.writeReference dir sym code gp`). For one image expression
`img : BL` over the proved Emit templates (FormLang/K*Emit.form, whose
*_img theorems prove mapU ... = kaAsm (compile ...) for every parameter):

  DIR/sym.bin  little-endian words of the Form normal form of img
  DIR/sym.o    normal form of KProcessObj.kpoObj sym img gp
               (ImgObject.objOfImg with prologue X64.pro gp)

Negative controls (`rows`) rewrite whole 4-word ISA rows of a proved image,
mirroring the Lean `ops.map` faults: SysIsa rows are li [0 rd n 0],
sub [2 rd a b], st [4 ra rs 0] (KAdmissionEmit.kaEncB).
Python only builds numerals and converts evaluated numerals to bytes.
"""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts' / 'kadmission'))
from reference import byte_list, bytes_term, copy_sources, nat, numeral_lsb, parse  # noqa: E402

LI, SUB, ST = 0, 2, 4


def nat_lit(k: int) -> str:
    out = 'zero'
    for _ in range(k):
        out = f'(succ {out})'
    return out


def _eval(imports: list[str], typ: str, expr: str):
    with tempfile.TemporaryDirectory() as tmp:
        copy_sources(tmp)
        src = Path(tmp) / 'KObjRef.form'
        src.write_text(''.join(f'import {m}\n' for m in imports) +
                       f'def kxRef : {typ} := {expr}\n', encoding='ascii')
        res = subprocess.run([str(ROOT / 'form'), '--eval', str(src), 'kxRef'],
                             capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        sys.exit(f'form --eval failed: {res.stdout}{res.stderr}')
    return parse(res.stdout)


def image(module: str, expr: str) -> list[int]:
    term, out = _eval([module], 'BL', expr), []
    while term != 'blnil':
        head, x, term = term
        if head != 'blcons':
            sys.exit(f'unexpected image constructor {head}')
        w = nat(x)
        if w >= 1 << 64:
            sys.exit('ISA word exceeds 64 bits')
        out.append(w)
    if len(out) % 4:
        sys.exit('image is not whole 4-word rows')
    return out


def bl_term(ws: list[int]) -> str:
    body = 'blnil'
    for w in reversed(ws):
        body = f'(blcons {numeral_lsb(w)} {body})'
    return body


def rows(ws: list[int], fix) -> list[int]:
    """Apply fix(row) -> row | None to every 4-word row; require some change."""
    out, hit = [], False
    for i in range(0, len(ws), 4):
        row = ws[i:i + 4]
        new = fix(row)
        if new is not None and new != row:
            row, hit = list(new), True
        out.extend(row)
    if not hit:
        sys.exit('control mutation matched no row')
    return out


def write_all(directory: Path, jobs: list[tuple[str, list[int], int]]) -> None:
    """write() each (sym, words, gp) in parallel: one kpoObj eval is ~45 s."""
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=min(8, len(jobs))) as pool:
        list(pool.map(lambda j: write(directory, *j), jobs))


def write(directory: Path, sym: str, ws: list[int], gp: int) -> None:
    head, body = _eval(['KProcessObj'], 'BR',
                       f'kpoObj {bytes_term(sym.encode())} {bl_term(ws)} {numeral_lsb(gp)}')
    if head != 'brok':
        sys.exit(f'{sym}: object writer failed')
    (directory / f'{sym}.bin').write_bytes(b''.join(w.to_bytes(8, 'little') for w in ws))
    (directory / f'{sym}.o').write_bytes(byte_list(body))
