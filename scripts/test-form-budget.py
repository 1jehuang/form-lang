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


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
