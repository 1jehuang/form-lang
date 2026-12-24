#!/usr/bin/env python3
"""Per-module mutant gate for the KService* Form ports (audit lane).

Each entry alters an implementation, statement or proof. Form must fail at
exactly that declaration. The unmutated files are checked by
scripts/check-form-audit.py."""
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
MUTANTS = [
    # Cancel bit, word append, non-owner branch and slot consumption.
    ('FormLang/KServiceWire.form', 'fun (q : Req) => putW eight (Req_epoch q) (TL (pick N (Req_cancel q) k1 nz)',
     'fun (q : Req) => putW eight (Req_epoch q) (TL (pick N (Req_cancel q) nz k1)', 'enc_eq'),
    ('FormLang/KServiceWire.form', 'natInd PA (fun (n : N) (t x : BS) => eq_refl (bsApp t x))',
     'natInd PA (fun (n : N) (t x : BS) => eq_refl x)', 'putW_app'),
    ('FormLang/KServiceSession.form', '(fun (hn : Same (eqN i (FR_o f)) no) => ih)',
     '(fun (hn : Same (eqN i (FR_o f)) no) => ih ih)', 'pg_bad'),
    ('FormLang/KServiceAdmission.form', '=> cr (pred (Cr_s c)) (fun',
     '=> cr (Cr_s c) (fun', 'acc_take'),
    ('FormLang/KServicePrefix.form', '(old : Holds (leb (succ (val (Req_epoch q))) (val (Acc_epoch (s (Req_owner q)))))) : RejU r u t :=',
     '(old : Holds (leb (succ (val (Req_epoch q))) (val (Acc_epoch (s (Req_owner q)))))) : RejU r u s :=', 'run_stale_after'),
]
def main():
    only = sys.argv[1:]
    if set(only) - {Path(f).stem for f, *_ in MUTANTS}:
        raise SystemExit('unknown module in service port controls')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        w = Path(tmp)
        (w / 'FormLang').mkdir()
        for file in (ROOT / 'FormLang').glob('*.form'):
            shutil.copyfile(file, w / 'FormLang' / file.name)
        for f, old, new, decl in MUTANTS:
            if only and Path(f).stem not in only:
                continue
            src = (w / f).read_text()
            if src.count(old) != 1:
                raise SystemExit(f'{f}: mutant anchor not unique: {decl}')
            (w / f).write_text(src.replace(old, new))
            r = subprocess.run([ROOT / 'form', '--check', f], cwd=w, env={'PATH': ''},
                               capture_output=True, text=True, timeout=120)
            (w / f).write_text(src)
            if r.returncode != 1 or f'declaration {decl} failed type checking' not in r.stderr:
                raise SystemExit(f'{f}: mutant not rejected at {decl}: {r.stderr[-400:]}')
            print(f'{f}: mutant rejected at {decl}')
main()
