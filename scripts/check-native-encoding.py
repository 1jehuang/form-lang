#!/usr/bin/env python3
"""Check the Form RV64 encoder and its boundary cases in actual native outputs."""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FORM = ROOT / 'form'
PROOFS = ROOT / 'scripts/native-encoding'
MACHINE = ROOT / 'scripts/kernel/machine/check.sh'
copy_deps = runpy.run_path(str(ROOT / 'scripts/test-program.py'))['copy_deps']

# Reviewed x5 expansions, independent of the host being tested. The same
# operands and word counts instantiate liW and generate the input and ELF pins.
LITERALS = (
    (0, 'nz', 'liS_zero', (0x00000293,)),
    (2047, 'le11', 'liS_2047', (0x7ff00293,)),
    (2048, '(pow2N r6n11)', 'liS_2048', (0x000012b7, 0x8002829b)),
    (4096, '(pow2N r6n12)', 'liS_4096', (0x000012b7,)),
    (1 << 31, 'le31', 'liS_p31', (0x000802b7, 0x00c29293)),
    (1 << 63, '(pow2N r6n63)', 'liS_p63', (0xf80002b7, 0x00c29293, 0x00c29293, 0x00c29293)),
    (2**64 - 2048, 'leMinus2048', 'liS_minus2048', (0x80000293,)),
    (2**64 - 1, '(leMask r6n64)', 'liS_minus1', (0xfff00293,)),
    (0x123456789abcdef0, 'ltD0', 'liS_tight',
     (0x012342b7, 0x5682829b, 0x00c29293, 0x89b28293, 0x00c29293, 0xbce28293, 0x00c29293, 0xef028293)),
)
B_SPAN, B_BACK, J_BACK = 0xfe0280e3, 0xfe028ee3, 0xffdff06f
B_FORWARD, J_FORWARD, B_MIN = 0x000280e3, 0x0010006f, 0x80028063
BRANCHES = (
    ('br_bit11_eq', 'bWord (pow2 rc11) zero zero zero', 0x000000e3),
    ('br_x5_eq', 'bWord (pow2 rc11) zero five zero', B_FORWARD),
    ('br_min_eq', 'riEncode (rbeq five zero (zsub (ofNat zero) (ofNat (pow2 (add five five)))))', B_MIN),
    ('br_span_eq', 'riEncode (rbeq five zero (zsub (ofNat zero) (ofNat eight)))', B_SPAN),
    ('br_back_eq', 'riEncode (rbeq five zero (zsub (ofNat zero) (ofNat one)))', B_BACK),
    ('jr_bit11_eq', 'jWord (pow2 rc11) zero', J_FORWARD),
    ('jr_min_eq', 'riEncode (rj (zsub (ofNat zero) (ofNat (pow2 bw_c18))))', 0x8000006f),
    ('jr_back_eq', 'riEncode (rj (zsub (ofNat zero) (ofNat one)))', J_BACK),
)


def binary(n, zero='nz', even='n0', odd='n1'):
    result = zero
    if n:
        for b in bin(n)[2:]:
            result = f'({even if b == "0" else odd} {result})'
    return result


def check(work, args, required=(), error=None):
    r = subprocess.run([FORM, *args], cwd=work, env={}, text=True, capture_output=True, timeout=120)
    log = r.stdout + r.stderr
    if error:
        if r.returncode != 1 or error not in log:
            raise RuntimeError(f'expected {error}: {log[-500:]}')
        return
    if r.returncode or r.stderr:
        raise RuntimeError(f'{args}: {log[-500:]}')
    # Require exact receipts. In particular the listed results may not carry
    # the axiom annotations of some unrelated imported declarations.
    lines = Counter(log.splitlines())
    for name in required:
        if lines[f'checked {name} by term'] != 1:
            raise RuntimeError(f'missing unique axiom-free proof: {name}')


def encoder(work):
    for module in ('LiteralExamples', 'LiteralCapacity', 'BranchExpanded'):
        copy_deps(work, module, PROOFS)
    text = '''import LiteralCapacity
import LiteralExamples

theorem pinSize (r n : Nat) (h : Lt n r6W) :
    And (Le one (r6len (liS r r6n12 (r6toS64 n)))) (Le (r6len (liS r r6n12 (r6toS64 n))) eight) := liS_length r n h
theorem pinLimit (r n : Nat) (h : Lt n r6W) :
    And (Le one (nrWLen (liW r n))) (Le (nrWLen (liW r n)) eight) := li_length r n h
theorem pinTight (r : Nat) : Eq Nat (r6len (liS r r6n12 (r6toS64 liS_witness))) eight := liS_tight r
'''
    proofs = ['liS_length', 'li_length', 'pinSize', 'pinLimit', 'pinTight', 'liS_witness_lt', 'lcExact']
    for x, witness, lemma, words in LITERALS:
        value = binary(x)
        size = {1: 'one', 2: 'two', 4: 'four', 8: 'eight'}[len(words)]
        name = f'pin_{lemma}'
        text += f'''theorem {name} : Eq Nat (nrWLen (liW five (val {value}))) {size} :=
  lcExact five {witness} {value} {size} decide ({lemma} five)
'''
        proofs.extend((lemma, name))
    (work / 'Lengths.form').write_text(text)
    check(work, ['--check', 'Lengths.form'], proofs)

    text = '''import BranchExpanded

theorem pinB (i : Int) (s r f : Nat) (hs : Lt s (pow2 five)) (hr : Lt r (pow2 five)) (hf : Lt f (pow2 three)) :
    Eq Nat (bType i s r f) (bWord (bits i (succ c12)) s r f) := btype_arith i s r f hs hr hf
theorem pinJ (i : Int) (r : Nat) (h : Lt r (pow2 five)) :
    Eq Nat (jType i r) (jWord (bits i (succ c20)) r) := jtype_arith i r h
theorem pinBZ (p t r : Nat) (hr : Le r c26) (hb : Le p (add t (pow2 (add five five)))) :
    Eq Nat (bWord (mul four (natMod (natSub (add t (pow2 rc11)) p) (pow2 rc11))) zero (add five r) zero)
      (riEncode (rbeq (add five r) zero (zsub (ofNat t) (ofNat p)))) := bz_word p t r hr hb
theorem pinJump (p t : Nat) (hb : Le p (add t (pow2 bw_c18))) :
    Eq Nat (jWord (mul four (natMod (natSub (add t (pow2 bw_c19)) p) (pow2 bw_c19))) zero)
      (riEncode (rj (zsub (ofNat t) (ofNat p)))) := jmp_word p t hb
'''
    proofs = ['btype_arith', 'jtype_arith', 'bz_word', 'jmp_word', 'pinB', 'pinJ', 'pinBZ', 'pinJump']
    for lemma, term, word in BRANCHES:
        name = f'pin_{lemma}'
        text += f'theorem {name} : Eq Nat ({term}) (val {binary(word)}) := {lemma}\n'
        proofs.extend((lemma, name))
    (work / 'Fields.form').write_text(text)
    check(work, ['--check', 'Fields.form'], proofs)


def fold(field, rows):
    """Quote the reviewed rows (or bytes) without reading compiler output."""
    # Share repeated cells and 32-cell blocks. A flat term for 4104 bytes is
    # too deeply nested. This is just function composition, no fingerprint.
    def apply(names, tail):
        for name in reversed(names):
            tail = f'({name} {tail})'
        return tail

    name = field.title()
    cons = 'W -> ' * len(rows[0]) + 'L -> L'
    code = f'''
def Fold{name} : Type4 := forall (W : Type2) (L : Type3), (W -> W) -> (W -> W) -> W -> ({cons}) -> L -> L
def proof{name} : Fold{name} := fun (W : Type2) (L : Type3) (e o : W -> W) (z : W) (c : {cons}) (nil : L) =>
'''
    cells, blocks, order = {}, {}, []
    for i in range(0, len(rows), 32):
        block = tuple(rows[i:i + 32])
        if block not in blocks:
            for cell in block:
                if cell not in cells:
                    cells[cell] = f'k{len(cells)}'
                    args = ' '.join(binary(n, 'z', 'e', 'o') for n in cell)
                    code += f'  let {cells[cell]} : L -> L := c {args};\n'
            blocks[block] = f'b{len(blocks)}'
            body = apply([cells[row] for row in block], 'x')
            code += f'  let {blocks[block]} : L -> L := fun (x : L) => {body};\n'
        order.append(blocks[block])
    return code + f'''  {apply(order, 'nil')}
theorem exact{name} : forall (P : Fold{name} -> Prop), P proof{name} -> P @{field} :=
  fun (P : Fold{name} -> Prop) (h : P proof{name}) => h
'''


def source(rows):
    return f'A {len(rows)}\n' + ''.join(' '.join(map(str, row)) + '\n' for row in rows)


def pins(rows, payload):
    return fold('image', rows) + fold('payload', [(b,) for b in payload])


def compile_pair(work, name, rows, words):
    image = b''.join(struct.pack('<4Q', *row) for row in rows)
    payload = b''.join(struct.pack('<I', word) for word in words)
    module, tape, elf = (work / (name + ext) for ext in ('.form', '.bin', '.elf'))
    module.write_text(source(rows) + pins(rows, payload))
    for kind, output in [('form', tape), ('elf', elf)]:
        check(work, ['--kind', kind, module, output], ['exactImage', 'exactPayload'])
    if tape.read_bytes() != image or elf.read_bytes()[0x5000:] != payload:
        raise RuntimeError(f'{name}: published rows or bytes differ from the checked folds')
    return (tape, elf), payload


def refuse(work, code, message):
    src, out = work / 'Wrong.form', work / 'Wrong.elf'
    src.write_text(code)
    out.write_bytes(b'prior artifact')
    check(work, ['--kind', 'elf', src, out], error=message)
    if out.read_bytes() != b'prior artifact':
        raise RuntimeError('a rejected build changed its output')


def probes(work):
    # Two identical one-row backedges span eight words and one word respectively.
    loads = [(0, 0, x, 0) for x, *_ in LITERALS]
    short = loads + [(6, 0, 1, 1), (6, 0, 1, 1), (7, 1, 1, 0)]
    words = [w for *_, seq in LITERALS for w in seq] + [B_SPAN, B_BACK, J_BACK, 0x73]
    (tape, elf), payload = compile_pair(work, 'Immediate', short, words)

    # Each run expands to 511 words. The forward B and J both advance 2048
    # bytes. At word 1024 the final branch targets word zero (-4096 bytes).
    run = [loads[-1]] * 63 + [(5, 0, 0, 0)] * 7
    expanded = list(LITERALS[-1][-1]) * 63 + [0x12000073] * 7
    long = [(6, 0, 0, 71), (7, 0, 71, 0)] + run * 2 + [(6, 0, 1, 142)]
    far, _ = compile_pair(work, 'Distance', long, [B_FORWARD, J_FORWARD] + expanded * 2 + [B_MIN, 0x73])

    # Change the implementation alone, then match its rows but retain stale bytes.
    changed = [(0, 0, 1, 0)] + short[1:]
    refuse(work, source(changed) + pins(short, payload), 'declaration exactImage failed type checking')
    refuse(work, source(changed) + pins(changed, payload), 'declaration exactPayload failed type checking')
    for rows in ([(6, 0, 0, 142)] + long[1:], long[:-1] + [(5, 0, 0, 0), (6, 0, 1, 143)]):
        refuse(work, source(rows) + fold('image', rows), 'native compiler rejected program')

    # Independently check the actual file headers, reset, per-row expansion,
    # label map and payload. No candidate code is executed.
    cmd = ['bash', MACHINE, FORM, 'rv64']
    env = dict(os.environ, TMPDIR=str(work))
    subprocess.run([*cmd, tape, elf, *far], cwd=ROOT, env=env, check=True, timeout=360)
    damaged = bytearray(elf.read_bytes())
    damaged[-16] ^= 0x80  # move the target of the eight-word backedge
    flip = work / 'Flip.elf'
    flip.write_bytes(damaged)
    r = subprocess.run([*cmd, tape, flip], cwd=ROOT, env=env, capture_output=True, text=True, timeout=120)
    if r.returncode != 1 or 'declaration part9 failed type checking' not in r.stderr or r.stdout:
        raise RuntimeError(f'unexpected mutated ELF verdict: {r.stdout}{r.stderr}')


if __name__ == '__main__':
    if sha256(FORM.read_bytes()).hexdigest() + '  form\n' != (ROOT / 'bootstrap/form.sha256').read_text():
        raise SystemExit('wrong Form host')
    with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        encoder(Path(tmp))
        probes(Path(tmp))
    print('Form: tight 1..8 word bound, 9 literal lengths, 8 B/J words, both ELF layouts and refusals passed')
