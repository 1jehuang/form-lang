#!/usr/bin/env python3
"""Check the Form port of the KernelLevel chain and kill one mutant per file.

Each FormLang/KernelLevel*.form root is checked with ./form --check. Then a
copy of FormLang (in a scratch directory) gets one implementation mutation,
which must be rejected at the named declaration. No Lean or lake is used.
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# (root, old, new, declaration that must fail)
MUTANTS = [
    ('KernelLevelTerm',
     'def piLevel (u v : Nat) : Nat := pick Nat (isZero v) zero (nmax u v)',
     'def piLevel (u v : Nat) : Nat := nmax u v',
     'kt_pi_level_reg'),
    ('KernelLevelRows',
     'def klLiftArm (a : Nat) : Nat := pick Nat (isZero a) zero (succ a)',
     'def klLiftArm (a : Nat) : Nat := succ a',
     'kl_lift_arm'),
    ('KernelLevelPool',
     'pick TOpt (leb (succ p) B) (tsome (klTLit p))',
     'pick TOpt (leb (succ p) B) (tsome (klTLit (succ p)))',
     'read_small'),
    ('KernelLevel',
     '(fun (Q2 : TL) (b : Nat) => krsome Q2 a b) (increment L B Q a)',
     '(fun (Q2 : TL) (b : Nat) => krsome Q2 b a) (increment L B Q a)',
     'finish_spec'),
    ('KernelLevelFrame',
     '(fsome (fstore s (mkPair (pFst body) (pFst target))))',
     '(fsome (fstore s (mkPair (pFst target) (pFst body))))',
     'commit_stack'),
]


def gate(root, old, new, decl):
    r = subprocess.run(['./form', '--check', f'FormLang/{root}.form'], cwd=ROOT,
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f'{root}.form does not check: {(r.stdout + r.stderr)[-500:]}')
    src = (ROOT / f'FormLang/{root}.form').read_text()
    if src.count(old) != 1:
        raise SystemExit(f'{root} mutant anchor drift: {old}')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang',
                        ignore=shutil.ignore_patterns('*.lean', '*.olean', '.lake'))
        shutil.copy2(ROOT / 'form', work / 'form')
        (work / f'FormLang/{root}.form').write_text(src.replace(old, new))
        r = subprocess.run(['./form', '--check', f'FormLang/{root}.form'], cwd=work,
                           capture_output=True, text=True)
        out = r.stdout + r.stderr
        if r.returncode == 0 or f'declaration {decl} failed' not in out:
            raise SystemExit(f'{root} mutant not rejected at {decl}: {out[-500:]}')
    print(f'{root}.form checked; mutant rejected at {decl}')


def main():
    only = set(sys.argv[1:])
    for m in MUTANTS:
        if not only or m[0] in only:
            gate(*m)


if __name__ == '__main__':
    main()
