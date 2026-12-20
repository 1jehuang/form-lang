"""Write the formboot carve/dispatch references from Form (no Lean).

Replaces the legacy CarveBytes.lean. Checks the Form proofs
  carve_encodeAll (X64CarveBytes.form): encodeAll kcProg = carveVals
  disp_bytes      (X64DispatchBytes.form): encodeAll dispProg = dispatchBytes
and FormBootRef.form (instruction start scans), then evaluates the four
references. Python only converts the evaluated numerals to bytes and text.

usage: python3 -B scripts/formboot/reference.py PATH
writes PATH, PATH.offsets, PATH.dispatch, PATH.dispatch.offsets
"""
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts' / 'kadmission'))
from reference import byte_list, parse  # noqa: E402

PROOFS = (('X64CarveBytes.form', 'carve_encodeAll'), ('X64DispatchBytes.form', 'disp_bytes'),
          ('FormBootRef.form', 'fbDispStarts'))
REF = ROOT / 'FormLang' / 'FormBootRef.form'


def form(*args: str) -> str:
    res = subprocess.run([str(ROOT / 'form'), *args], capture_output=True, text=True)
    if res.returncode != 0:
        sys.exit(res.stdout + res.stderr)
    return res.stdout


def check(item):
    source, theorem = item
    if f'checked {theorem} by term' not in form('--check', str(ROOT / 'FormLang' / source)).splitlines():
        sys.exit(f'{source}: {theorem} not checked')


def unary(term) -> int:
    n = 0
    while term != 'zero':
        head, term = term
        if head != 'succ':
            sys.exit(f'unexpected Nat constructor {head}')
        n += 1
    return n


def nats(term) -> list[int]:
    out = []
    while term != 'nil':
        head, x, term = term
        if head != 'cons':
            sys.exit(f'unexpected list constructor {head}')
        out.append(unary(x))
    return out


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit('expected a reference path')
    path = sys.argv[1]
    names = ('carveVals', 'fbCarveStarts', 'dispatchBytes', 'fbDispStarts')
    with ThreadPoolExecutor(len(PROOFS) + len(names)) as pool:
        checks = [pool.submit(check, p) for p in PROOFS]
        evals = [pool.submit(form, '--eval', str(REF), n) for n in names]
        for c in checks:
            c.result()
        carve, cstarts, disp, dstarts = (parse(e.result()) for e in evals)
    vals = nats(carve)
    if any(v > 255 for v in vals):
        sys.exit('carveVals: not byte values')
    Path(path).write_bytes(bytes(vals))
    Path(path + '.offsets').write_text(' '.join(map(str, nats(cstarts))))
    Path(path + '.dispatch').write_bytes(byte_list(disp))
    Path(path + '.dispatch.offsets').write_text(' '.join(map(str, nats(dstarts))))


if __name__ == '__main__':
    main()
