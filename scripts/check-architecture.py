#!/usr/bin/env python3
"""Check the Form ports of FormLang/Architecture/*.lean and kill one mutant per gate.

Each port lives in FormLang/ (Form imports are sibling-only, so a file under
FormLang/Architecture/ could not import NatCompiler or IsaCost). Every gate:
./form --check on the port, all named declarations reported checked, then a
copy-based implementation mutant that must fail at a named declaration.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]

# (module, required declarations, mutant anchor, replacement, rejecting declaration)
GATES = [
    ('ArchCore',
     ['Implements', 'Run', 'implements_total', 'implements_refines', 'implements_trace',
      'Certified', 'skip_implements', 'skip_trace'],
     # Run starts the compiled image at pc 1 instead of 0.
     'Steps (compile (prog a)) (ofNat zero) s', 'Steps (compile (prog a)) (ofNat (succ zero)) s',
     'implements_total'),
    ('ArchDominance',
     ['Dominates', 'beats', 'beats_sound', 'beats_complete', 'beats_iff',
      'beats_ex_eq', 'beats_ex_trade', 'beats_ex_flush'],
     # The executable test forgets that flush can be the strictly better resource.
     '(orB (leb (succ (cBranch a)) (cBranch b)) (leb (succ (cFlush a)) (cFlush b)))))\ndef beats',
     '(orB (leb (succ (cBranch a)) (cBranch b)) no)))\ndef beats',
     'beats_sound'),
    ('ArchExample',
     ['inc', 'mutant', 'inc_spec', 'succ_ne_self', 'mutant_fails'],
     # The implementation adds 2 instead of 1.
     'def inc : Stmt := addConst one', 'def inc : Stmt := addConst two',
     'inc_spec'),
    ('ArchBootIret',
     ['canonical', 'canonB', 'canonB_iff', 'segOk', 'iretCheck', 'iretOutcome',
      'canon_zero', 'sel_null_rejected', 'sel_ok_16'],
     # The selector check demands TI = 1 (LDT) instead of TI = 0 (GDT). A mutant
     # of canonB instead exhausts the budget unfolding unary 2^47, not a refutation.
     '(beq (natMod (natDiv sel n4) two) zero)', '(beq (natMod (natDiv sel n4) two) one)',
     'sel_ok_16'),
    ('ArchTemporal',
     ['le_zero', 'le_succ_cases', 'weakFair_progress_nn'],
     # The finishing step is used at m instead of m + 1.
     'absent (succ m) (natLe_step n m (and_left hm))', 'absent m (and_left hm)',
     'weakFair_progress_nn'),
]


def check(work, module):
    return subprocess.run(['./form', '--check', f'FormLang/{module}.form'], cwd=work,
                          capture_output=True, text=True)


def main():
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang',
                        ignore=shutil.ignore_patterns('*.lean', '*.olean', 'Architecture'))
        shutil.copy2(ROOT / 'form', work / 'form')
        for module, decls, old, new, decl in GATES:
            r = check(ROOT, module)
            out = r.stdout + r.stderr
            missing = [d for d in decls if f'checked {d} by ' not in out]
            if r.returncode != 0 or missing:
                raise SystemExit(f'{module} failed: missing {missing}: {out[-500:]}')
            src = (ROOT / f'FormLang/{module}.form').read_text()
            if src.count(old) != 1:
                raise SystemExit(f'{module} mutant anchor drift: {old!r}')
            path = work / f'FormLang/{module}.form'
            path.write_text(src.replace(old, new))
            r = check(work, module)
            out = r.stdout + r.stderr
            path.write_text(src)
            if r.returncode == 0 or f'declaration {decl} failed type checking' not in out:
                raise SystemExit(f'{module} mutant not rejected at {decl}: {out[-500:]}')
            print(f'{module}: {len(decls)} declarations checked, mutant rejected at {decl}')


if __name__ == '__main__':
    main()
