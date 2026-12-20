"""Reference form_invoke text without Lean.

The bytes are invokeBytes in FormLang/X64InvokeExpected.form, which Form proves
(FormLang/X64InvokeBytes.form)
is the encoder image of the invoke program (invoke_bytes: encodeAll ivProg =
brok invokeBytes). Instruction boundaries come from the per-instruction
segments ivB0..ivBn of the same proof (en_k composes them in order).
Usage: invoke_ref.py OUTDIR  -> OUTDIR/expected, OUTDIR/expected.offsets
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'FormLang' / 'X64InvokeBytes.form'
DATA = ROOT / 'FormLang' / 'X64InvokeExpected.form'


def literal(body):
    out = []
    for item in body.split('(bscons ')[1:]:
        digits = []
        for tok in re.findall(r'n[01]|nz', item):
            if tok == 'nz':
                break
            digits.append(int(tok[1]))
        out.append(sum(b << i for i, b in enumerate(digits)))
    if not body.rstrip(')').endswith('bsnil') or any(v > 255 for v in out):
        raise ValueError('unexpected Bytes literal')
    return bytes(out)


def read(text=None):
    text = SOURCE.read_text(encoding='ascii') if text is None else text
    m = re.search(r'^def invokeBytes : Bytes := (.*)$', DATA.read_text(encoding='ascii'), re.M)
    if not m:
        raise ValueError('missing def invokeBytes')
    code = literal(m.group(1))
    segs = dict((int(k), literal(v)) for k, v in re.findall(r'^def ivB(\d+) : Bytes := (.*)$', text, re.M))
    if sorted(segs) != list(range(len(segs))) or b''.join(segs[k] for k in range(len(segs))) != code:
        raise ValueError('segments do not compose invokeBytes')
    offs, pos = [], 0
    for k in range(len(segs)):
        offs.append(pos)
        pos += len(segs[k])
    if len(code) != 370:
        raise ValueError(f'expected 370 bytes, got {len(code)}')
    return code, offs


if __name__ == '__main__':
    out = Path(sys.argv[1])
    code, offs = read()
    (out / 'expected').write_bytes(code)
    (out / 'expected.offsets').write_text(' '.join(map(str, offs)) + '\n')
