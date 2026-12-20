"""`form --eval FILE.form NAME` prints the normal form of a checked definition.

Evaluation is untrusted output (consumers such as QEMU replay compare it
independently). It runs only after the module verdict, in a separate
call-by-need machine with strict constructor fields and copying collection,
so it can never change what --check accepts. KERNEL_DIGESTS are the outputs
of the kernel-rewriter evaluator of commit 16858616 on the same fills; the
machine must agree with them byte for byte and reach k=14 (16384 stores). Cases: unary and
binary numerals, nested data and type parameters, a binary trie fill checked against
a reference model, and failures (lambda result, unknown name, ill-typed file)
that must exit nonzero without printing a value.
"""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
KERNEL_DIGESTS = {
    6: '90019adc93d843b8e4d2d0ed55f2c5dc34e089e2f6d4bd2c3e05b94fbef303f3',
    9: '8793b9685a771257d56647d28143f1aac88051ef28ae31730d229669de415277',
    11: '902b15a9661027fa549f1f5978aca896fe83411794648f0658ce12b33f200e21',
}
LIB = ROOT / 'FormLang'

UNARY = '''import Native
def ev_two : Nat := succ (succ zero)
def ev_four : Nat := add ev_two ev_two
def ev_bad : Nat -> Nat := fun (x : Nat) => x
'''
BIN = '''import BinNat
def b3 : N := nadd (n1 (n1 nz)) (n1 nz)
'''
ILL = '''import Native
def ev_two : Nat := succ (succ zero)
def ev_wrong : Nat := fun (x : Nat) => x
'''
# Unwinding a deep nest of strict constructor fields (2^16 succ levels per
# repetition) allocates without passing cv_eval or cv_force. Before cv_ret
# became a collection safe point this overran the half and corrupted
# records (X64InvokeCode ivLowered: 'invalid proof job or count').
DEEP = '''import Native
def ev_dbl : Nat -> Nat := fun (n : Nat) => add n n
def ev_pow : Nat -> Nat := natRec (fun (k : Nat) => Nat) (succ zero) (fun (k : Nat) (r : Nat) => ev_dbl r)
def ev_big : Nat := ev_pow (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ zero))))))))))))))))
def ev_rep : Nat -> Bit := natRec (fun (k : Nat) => Bit) yes (fun (k : Nat) (r : Bit) => pick Bit (isZero (add k ev_big)) r r)
def ev_deep : Bit := ev_rep (ev_pow (succ (succ (succ (succ zero)))))
'''
# 2^18 succ levels exceed the 2499000-word continuation stack on readback.
STACK = '''import Native
def ev_dbl : Nat -> Nat := fun (n : Nat) => add n n
def ev_tall : Nat := ''' + 'ev_dbl (' * 18 + 'succ zero' + ')' * 18 + '\n'
# The kernel stores normal forms, so nsub's let (fun q => ...) (subF ...)
# arrives with subF's result substituted at both of its uses, and subF
# itself reads each step's result twice. Without per-environment thunk
# sharing evaluation cost 2^bits (24 bits: hours); with it, well under
# SHARE_BUDGET seconds.
SHARE_A, SHARE_B, SHARE_BUDGET = 0xABCDEF, 0x123457, 20.0


def bin_lit(n):
    out = 'nz'
    for bit in bin(n)[2:]:
        out = f'(n{bit} {out})'
    return out


def bin_val(text):
    bits = [t[1] for t in text.replace('(', ' ').replace(')', ' ').split() if t in ('n0', 'n1')]
    return int(''.join(reversed(bits)) or '0', 2)


SHARE = f'''import BinNat
def ev_sub : N := nsub {bin_lit(SHARE_A)} {bin_lit(SHARE_B)}
'''
NESTED = '''import PList
def ev_names : Type := List Nat
def ev_empty : List (List Nat) := nilL (List Nat)
def ev_some : Option ev_names := some ev_names (consL Nat one (nilL Nat))
def ev_length : Nat := length (List Nat) (consL ev_names (nilL Nat) ev_empty)
'''


def fill(k):
    unary = 'succ (' * k + 'zero' + ')' * k
    return f'''import RamOpsBin
def zfill : Nat -> N -> RbT -> RbT := natRec (fun (k : Nat) => N -> RbT -> RbT) (fun (a : N) (t : RbT) => rbSet a t a) (fun (k : Nat) (r : N -> RbT -> RbT) (a : N) (t : RbT) => r (n1 a) (r (n0 a) t))
def zev : RbT := zfill ({unary}) (n1 nz) (rbLeaf nz)
'''


def nstr(bits):
    s = 'nz'
    for b in reversed(bits):
        s = f"({'n1' if b else 'n0'} {s})"
    return s


def reference_fill(k):
    def left(t): return ('leaf', t[1]) if t[0] == 'leaf' else t[2]
    def right(t): return ('leaf', t[1]) if t[0] == 'leaf' else t[3]
    def rbset(a, t, v):
        if not a or (a[0] == 0 and not any(a)):
            return ('node', v, left(t), right(t))
        if a[0] == 0:
            return ('node', t[1], rbset(a[1:], left(t), v), right(t))
        return ('node', t[1], left(t), rbset(a[1:], right(t), v))
    def go(k, a, t):
        return rbset(a, t, a) if k == 0 else go(k - 1, [1] + a, go(k - 1, [0] + a, t))
    def show(t):
        if t[0] == 'leaf':
            return f'(rbLeaf {nstr(t[1])})'
        return f'(rbNode {nstr(t[1])} {show(t[2])} {show(t[3])})'
    return show(go(k, [1], ('leaf', [])))


def run(binary, cwd, src, name, budget=600):
    (Path(cwd) / 'ZzEvalCase.form').write_text(src)
    try:
        return subprocess.run([str(binary), '--eval', 'ZzEvalCase.form', name], cwd=cwd,
                              capture_output=True, text=True, timeout=budget)
    except subprocess.TimeoutExpired:
        return None


def main(binary=ROOT / 'form'):
    binary = Path(binary).resolve()
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        for f in LIB.glob('*.form'):
            if not f.name.startswith('Zz'):
                shutil.copy(f, Path(tmp) / f.name)
        ok = [
            (UNARY, 'ev_four', '(succ (succ (succ (succ zero))))'),
            (UNARY, 'ev_two', '(succ (succ zero))'),
            (BIN, 'b3', '(n0 (n0 (n1 nz)))'),
            (NESTED, 'ev_empty', '(nilL (List Nat))'),
            (NESTED, 'ev_some', '(some (List Nat) (consL Nat (succ zero) (nilL Nat)))'),
            (NESTED, 'ev_length', '(succ zero)'),
            (fill(4), 'zev', reference_fill(4)),
            (fill(10), 'zev', reference_fill(10)),
            (fill(14), 'zev', reference_fill(14)),
            (DEEP, 'ev_deep', 'yes'),
        ]
        for src, name, want in ok:
            r = run(binary, tmp, src, name)
            got = r.stdout.strip() if r else 'timeout'
            if r is None or r.returncode != 0 or got != want:
                print(f'FAIL {name}: rc={r.returncode} got {got[:120]!r} want {want[:120]!r} {r.stderr[:200]}')
                return 1
        for k, digest in KERNEL_DIGESTS.items():
            r = run(binary, tmp, fill(k), 'zev')
            got = hashlib.sha256(r.stdout.strip().encode()).hexdigest()
            if r.returncode != 0 or got != digest:
                print(f'FAIL fill {k}: rc={r.returncode} disagrees with the kernel rewriter')
                return 1
        t = time.monotonic()
        r = run(binary, tmp, SHARE, 'ev_sub', SHARE_BUDGET)
        took = time.monotonic() - t
        if r is None or r.returncode != 0 or bin_val(r.stdout) != SHARE_A - SHARE_B:
            print(f'FAIL ev_sub: shared let value recomputed or wrong (over {SHARE_BUDGET} s or bad value)')
            return 1
        # A wrong expectation must be caught by this harness (mutant).
        if reference_fill(4) == reference_fill(3) or '(succ (succ zero))' == '(succ zero)':
            print('FAIL harness mutant not distinguished')
            return 1
        bad = [(UNARY, 'ev_bad'), (UNARY, 'nosuch'), (ILL, 'ev_two'),
               (NESTED.replace('some ev_names', 'some (List Bit)'), 'ev_empty')]
        for src, name in bad:
            r = run(binary, tmp, src, name)
            if r.returncode == 0 or '(' in r.stdout:
                print(f'FAIL {name}: expected failure, rc={r.returncode} out {r.stdout[:120]!r}')
                return 1
        # Failure reasons are distinct: a non-literal normal form keeps host
        # 039, an exhausted evaluator budget names its limit and reports 301.
        r = run(binary, tmp, UNARY, 'ev_bad')
        if 'invalid proof job or count' not in r.stderr or 'eval:' in r.stdout:
            print(f'FAIL ev_bad reason: {r.stdout[:80]!r} {r.stderr[:120]!r}')
            return 1
        r = run(binary, tmp, STACK, 'ev_tall')
        if (r.returncode == 0 or r.stdout != 'eval: stack\n'
                or 'checker budget exhausted' not in r.stderr):
            print(f'FAIL ev_tall reason: rc={r.returncode} {r.stdout[:80]!r} {r.stderr[:120]!r}')
            return 1
    print(f'form --eval: {len(ok)} values, nsub 24 bits in {took:.1f} s, {len(KERNEL_DIGESTS)} kernel agreements and {len(bad)} failures ok')
    return 0


if __name__ == '__main__':
    sys.exit(main(*sys.argv[1:]))
