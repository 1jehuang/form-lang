"""Exhausting the kernel's fuel, heap or stacks is reported distinctly.

Definitions are folded constants, unfolded only on demand (lazy delta), so
a closed unary 2^47 can be stated and compared with itself or with a
one-step unfolding. Forcing its normal form still runs out of budget,
which must not be reported as a refutation ("failed type checking").
Small instances and genuine type errors keep their usual verdicts, and a
declaration's own budget does not leak into the next one.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

PRELUDE = '''import Native
def dbl : Nat -> Nat := natRec (fun (k : Nat) => Nat) zero (fun (k : Nat) (r : Nat) => succ (succ r))
def pow2 : Nat -> Nat := natRec (fun (k : Nat) => Nat) (succ zero) (fun (k : Nat) (r : Nat) => dbl r)
def n6 : Nat := succ (succ (succ (succ (succ (succ zero)))))
def n47 : Nat := add (add (add (add (add (add (add n6 n6) n6) n6) n6) n6) n6) (succ (succ (succ (succ (succ zero)))))
'''
BUDGET = 'failed: checker budget exhausted (fuel, heap or stack), not a refutation'


def main(binary=ROOT/'form'):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        shutil.copy(ROOT/'FormLang'/'Native.form', Path(tmp)/'Native.form')
        source = Path(tmp)/'Budget.form'

        def check(text):
            source.write_text(PRELUDE + text)
            return subprocess.run([binary, '--check', source], text=True,
                                  capture_output=True, timeout=120)

        ok = check('def small : Nat := pow2 n6\n'
                   'theorem self (P : Nat -> Prop) (h : P small) : P small := h\n'
                   'theorem unfolded (P : Nat -> Prop) (h : P small) : P (dbl (pow2 (succ (succ (succ (succ (succ zero))))))) := h\n')
        assert ok.returncode == 0, ok
        lazy = check('def big : Nat := pow2 n47\n'
                     'theorem self (P : Nat -> Prop) (h : P (pow2 n47)) : P (pow2 n47) := h\n'
                     'theorem big_self (P : Nat -> Prop) (h : P big) : P big := h\n'
                     'def bigger : Nat := succ big\n'
                     'theorem step (P : Nat -> Prop) (h : P bigger) : P (succ big) := h\n'
                     'theorem prop_pi (h : EqNat bigger bigger) : EqNat bigger (succ big) := h\n'
                     'def big2 : Nat := pow2 n47\n'
                     'theorem twins (P : Nat -> Prop) (h : P big2) : P big := h\n'
                     'theorem after (P : Nat -> Prop) (h : P n6) : P n6 := h\n')
        assert lazy.returncode == 0, lazy
        forced = check('def big : Nat := pow2 n47\n'
                       'theorem forced (P : Nat -> Prop) (h : P (add big zero)) : P (add zero big) := h\n')
        assert forced.returncode != 0 and 'forced ' + BUDGET in forced.stderr, forced
        # Each declaration has its own fuel: cheap ones before and the
        # forced one are reported separately, the forced one as budget.
        perdecl = check('def big : Nat := pow2 n47\n'
                        'theorem cheap (P : Nat -> Prop) (h : P big) : P big := h\n'
                        'theorem forced (P : Nat -> Prop) (h : P (add big zero)) : P (add zero big) := h\n')
        assert perdecl.returncode != 0 and 'cheap' not in perdecl.stderr, perdecl
        assert 'forced ' + BUDGET in perdecl.stderr, perdecl
        # natRec iota at n47 needs a full delta normal form: budget, not refutation.
        rec = check('def n46 : Nat := add (add (add (add (add (add (add n6 n6) n6) n6) n6) n6) n6) (succ (succ (succ (succ zero))))\n'
                    'theorem iota (P : Nat -> Prop) (h : P (pow2 n47)) : P (dbl (pow2 n46)) := h\n')
        assert rec.returncode != 0 and 'iota ' + BUDGET in rec.stderr, rec
        bad = check('theorem wrong (P : Nat -> Prop) (h : P n6) : P n47 := h\n')
        assert bad.returncode != 0 and 'wrong failed type checking' in bad.stderr, bad
        assert BUDGET not in bad.stderr, bad
        folded = check('def big : Nat := pow2 n47\n'
                       'theorem wrong (P : Nat -> Prop) (h : P big) : P (succ big) := h\n')
        assert folded.returncode != 0, folded
        # Theorems are opaque, so only a proposition may be one: a data
        # "theorem" would hide its value from conversion.
        data = check('theorem datum : Nat := succ (succ (succ zero))\n')
        assert data.returncode != 0 and 'datum failed type checking' in data.stderr, data
        # Lazy comparison gives up (different heads, no binders), so the
        # full delta normal form decides.
        deep = check('def k1 : Nat := pow2 n6\n'
                     'theorem deep (P : Nat -> Prop) (h : P (add k1 k1)) : P (pow2 (succ n6)) := h\n')
        assert deep.returncode == 0, deep
    print('PASS: lazy delta states 2^47; forcing it exhausts, distinct from refutation')
    imported(binary)
    mutant(binary)


GARBAGE = '''def gdbl : Nat -> Nat := natRec (fun (k : Nat) => Nat) zero (fun (k : Nat) (r : Nat) => succ (succ r))
def gpow : Nat -> Nat := natRec (fun (k : Nat) => Nat) (succ zero) (fun (k : Nat) (r : Nat) => gdbl r)
def g16 : Nat := succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ zero)))))))))))))))
theorem garbage (P : Nat -> Prop) (h : P (add (gpow g16) (succ zero))) : P (add (succ zero) (gpow g16)) := h
'''


def imported(binary):
    """A real case: X64Proof (camel's compiler glue, cb_post onwards) after
    its large import closure, once as written and once after a declaration
    that leaves a dirty heap. Both must check: a verdict may not depend on
    fuel spent, or garbage left, by the imports or earlier declarations.
    Before per-declaration fuel and collect-and-retry, cb_ih exhausted."""
    case = (ROOT/'FormLang'/'X64Proof.form').read_text()
    at = case.index('theorem cb_post')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        for path in (ROOT/'FormLang').glob('*.form'):
            shutil.copy(path, Path(tmp)/path.name)
        for name, text in (('Case', case), ('Dirty', case[:at] + GARBAGE + case[at:])):
            source = Path(tmp)/f'{name}.form'
            source.write_text(text)
            r = subprocess.run([binary, '--check', source], text=True,
                               capture_output=True, timeout=900)
            assert r.returncode == 0 and 'checked compile_correct_k by term' in r.stdout, (name, r.stderr)
    print('PASS: lemmas after a large import check, also after a dirty heap')


RETRY_BUG = 'failed: checker bug, retry stack differs from declaration start'


def mutant(binary):
    """The retry asserts sp and floor equal their declaration-start values.
    A kernel that restores sp + 1 must abort with its own verdict, never
    reporting a refutation or exhaustion."""
    restore = 'floor = [9948]\nsp = [9947]\n'
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        tmp = Path(tmp)
        shutil.copytree(ROOT/'bootstrap', tmp/'bootstrap')
        term = tmp/'bootstrap'/'term.form'
        text = term.read_text()
        assert text.count(restore) == 1, 'retry restore not found'
        term.write_text(text.replace(restore, 'floor = [9948]\nsp = [9947] + 1\n'))
        bad = tmp/'mutant'
        r = subprocess.run([binary, '--rebuild', bad], cwd=tmp, text=True,
                           capture_output=True, timeout=600)
        assert r.returncode == 0 and bad.exists(), r
        shutil.copy(ROOT/'FormLang'/'Native.form', tmp/'Native.form')
        source = tmp/'Budget.form'
        source.write_text(PRELUDE + 'def big : Nat := pow2 n47\n'
                          'theorem forced (P : Nat -> Prop) (h : P (add big zero)) : P (add zero big) := h\n')
        r = subprocess.run([bad, '--check', source], text=True,
                           capture_output=True, timeout=120)
        assert r.returncode != 0 and RETRY_BUG in r.stderr, r
        assert BUDGET not in r.stderr and 'failed type checking' not in r.stderr, r
    print('PASS: a broken retry stack restore aborts with its own verdict')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
