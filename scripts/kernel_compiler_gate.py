#!/usr/bin/env python3
"""Form replacement for scripts/KernelCompilerGate.lean (no Lean).

Each mode writes a Form module importing KernelAcceptBin and checks it with
./form --check, so every verdict is a kernel-checked theorem:
  source PATH  Eq fsOS (fsParse text) (some Stmt (kcall2 1024 128 16))
  check PATH   Holds (kbAcceptBytes 1024 128 16 bytes), which kb_sound
               turns into kcAcceptBytes, and the certificate
               Valid (kiOvr (kcDecoded bytes) kiOUT mem0) (kcall2 1024 128 16)
               from kc_of_bytes, i.e. the image is the decoded input bytes.
  test         the reference image (kcAsm, read back with --eval) is accepted
               and 9 negative artifact controls are rejected (Eq Bit _ no).
Python only reads files, serializes numerals and reads back --eval output.
"""
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from form_reference import ROOT, copy_sources, nat, unary_list  # noqa: E402

PARAMS = (1024, 128, 16)


def args(kf=PARAMS[0], po=PARAMS[1], vs=PARAMS[2]) -> str:
    return f'{nat(kf)} {nat(po)} {nat(vs)}'


def nlist(name: str, xs) -> str:
    """NList literal split into chunks (bounded nesting), shared numerals."""
    xs = list(xs)
    vals = sorted(set(xs))
    out = [f'def {name}V{v} : Nat := {nat(v)}' for v in vals]
    chunks = [xs[i:i + 64] for i in range(0, len(xs), 64)] or [[]]
    for i, c in enumerate(chunks):
        body = 'nil'
        for x in reversed(c):
            body = f'(cons {name}V{x} {body})'
        out.append(f'def {name}C{i} : NList := {body}')
    body = 'nil'
    for i in reversed(range(len(chunks))):
        body = f'(kaApp {name}C{i} {body})'
    out.append(f'def {name} : NList := {body}')
    return '\n'.join(out)


def run(name: str, text: str, mode: str = '--check', target: str = '') -> str:
    with tempfile.TemporaryDirectory(dir=Path(__import__('os').environ.get('JCODE_SCRATCH_DIR', '/tmp'))) as tmp:
        copy_sources(tmp)
        src = Path(tmp) / f'{name}.form'
        src.write_text('import KernelAcceptBin\n' + text + '\n', encoding='ascii')
        cmd = [str(ROOT / 'form'), mode, str(src)] + ([target] if target else [])
        res = subprocess.run(cmd, capture_output=True, text=True)
        out = res.stdout + res.stderr
        if res.returncode != 0 or (mode == '--check' and 'failed' in out):
            sys.exit(f'{name}: rejected by Form: {out.strip().splitlines()[-1] if out.strip() else res.returncode}')
        return res.stdout


def accept_theorems(b: bytes) -> str:
    return '\n'.join([
        nlist('kgB', b),
        f'theorem kg_accept : Holds (kbAcceptBytes {args()} kgB) := holds_yes',
        f'theorem kg_cert : Valid (kiOvr (kcDecoded kgB) kiOUT mem0) (kcall2 {args()}) := kb_cert {args()} kgB kg_accept',
    ])


def source(path: str) -> None:
    text = Path(path).read_bytes()
    # Lean: (parseString source).map ser == some (ser handler).
    run('KgSource', nlist('kgS', text) + '\ndef kgSerOk : fsOS -> Bit := optionRec Stmt (fun (o : fsOS) => Bit) no '
        f'(fun (s : Stmt) => fsNlEq (fsSer s) (fsSer (kcall2 {args()})))\n'
        'theorem kg_source : Holds (kgSerOk (fsParse kgS)) := holds_yes')
    print(f'PASS: {len(text)} source bytes parse to kcall2 1024 128 16')


def check(path: str) -> None:
    b = Path(path).read_bytes()
    run('KgCheck', accept_theorems(b))
    print(f'PASS: certified handler fetched from {len(b)} supplied bytes')


def reference() -> bytes:
    out = run('KgRef', f'def kgRef : NList := kcAsm {args()}', '--eval', 'kgRef')
    return b''.join(struct.pack('<Q', w) for w in unary_list(out))


def test() -> None:
    b = reference()
    controls = [b[:-1], b + b'\0', b + bytes(8)]
    for i in (0, 7, 8, len(b) // 2, len(b) - 1):
        m = bytearray(b)
        m[i] ^= 1
        controls.append(bytes(m))
    # One module per artifact: Form rejects source files over 128 KiB.
    run('KgTest', accept_theorems(b) + f'\ntheorem kg_reject_params : Eq Bit (kbAcceptBytes {args(2048)} kgB) no := eq_refl no')
    for k, c in enumerate(controls):
        run(f'KgTest{k}', nlist(f'kgM{k}', c) + f'\ntheorem kg_reject{k} : Eq Bit (kbAcceptBytes {args()} kgM{k}) no := eq_refl no')
    print(f'PASS: {len(b)} handler bytes and {len(controls) + 1} negative artifact controls')


def main(argv) -> None:
    if argv[:1] == ['source'] and len(argv) == 2:
        source(argv[1])
    elif argv[:1] == ['check'] and len(argv) == 2:
        check(argv[1])
    elif argv == ['test']:
        test()
    else:
        sys.exit('usage: source PATH | check PATH | test')


if __name__ == '__main__':
    main(sys.argv[1:])
