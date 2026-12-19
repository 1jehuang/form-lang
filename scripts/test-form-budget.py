"""Exhausting the kernel's fuel, heap or stacks is reported distinctly.

The term kernel keeps every checked term in hash-consed beta/iota normal
form and globals are transparent, so merely stating a closed unary 2^47
has to build it. That runs out of budget, which must not be reported as a
refutation ("failed type checking"). Small instances and genuine type
errors keep their usual verdicts.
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
                   'theorem self (P : Nat -> Prop) (h : P small) : P small := h\n')
        assert ok.returncode == 0, ok
        for text in ('def big : Nat := pow2 n47\n',
                     'theorem self (P : Nat -> Prop) (h : P (pow2 n47)) : P (pow2 n47) := h\n'):
            result = check(text)
            assert result.returncode != 0 and BUDGET in result.stderr, (text, result)
        bad = check('theorem wrong (P : Nat -> Prop) (h : P n6) : P n47 := h\n')
        assert bad.returncode != 0 and 'wrong failed type checking' in bad.stderr, bad
        assert BUDGET not in bad.stderr, bad
    print('PASS: budget exhaustion is distinct from refutation')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
