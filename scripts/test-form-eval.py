"""`form --eval FILE.form NAME` prints the normal form of a checked definition.

Evaluation is untrusted output (consumers such as QEMU replay compare it
independently). It runs only after the module verdict, with the kernel's own
rewriter, so it can never change what --check accepts. Cases: unary and
binary numerals, a value through imports, a binary trie fill checked against
a reference model, and failures (lambda result, unknown name, ill-typed file)
that must exit nonzero without printing a value.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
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


def run(binary, cwd, src, name):
    (Path(cwd) / 'ZzEvalCase.form').write_text(src)
    return subprocess.run([str(binary), '--eval', 'ZzEvalCase.form', name], cwd=cwd,
                          capture_output=True, text=True, timeout=600)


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
            (fill(4), 'zev', reference_fill(4)),
            (fill(10), 'zev', reference_fill(10)),
        ]
        for src, name, want in ok:
            r = run(binary, tmp, src, name)
            got = r.stdout.strip()
            if r.returncode != 0 or got != want:
                print(f'FAIL {name}: rc={r.returncode} got {got[:120]!r} want {want[:120]!r} {r.stderr[:200]}')
                return 1
        # A wrong expectation must be caught by this harness (mutant).
        if reference_fill(4) == reference_fill(3) or '(succ (succ zero))' == '(succ zero)':
            print('FAIL harness mutant not distinguished')
            return 1
        bad = [(UNARY, 'ev_bad'), (UNARY, 'nosuch'), (ILL, 'ev_two')]
        for src, name in bad:
            r = run(binary, tmp, src, name)
            if r.returncode == 0 or '(' in r.stdout:
                print(f'FAIL {name}: expected failure, rc={r.returncode} out {r.stdout[:120]!r}')
                return 1
    print('form --eval: 5 values and 3 failures ok')
    return 0


if __name__ == '__main__':
    sys.exit(main(*sys.argv[1:]))
