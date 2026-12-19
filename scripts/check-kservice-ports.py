#!/usr/bin/env python3
"""Per-module mutant gate for the KService* Form ports (audit lane).

Each entry alters one ported statement; ./form --check must then fail at
exactly that declaration. The unmutated files are checked by
scripts/check-form-audit.py."""
import os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
MUTANTS = [
    ('FormLang/KServicePrefix.form', '(old : Holds (leb (succ (val (Req_epoch q))) (val (Acc_epoch (s (Req_owner q)))))) : RejU r u t :=',
     '(old : Holds (leb (succ (val (Req_epoch q))) (val (Acc_epoch (s (Req_owner q)))))) : RejU r u s :=', 'run_stale_after'),
]
def main():
    only = sys.argv[1:]
    for f, old, new, decl in MUTANTS:
        if only and Path(f).stem not in only:
            continue
        src = (ROOT / f).read_text()
        if src.count(old) != 1:
            raise SystemExit(f'{f}: mutant anchor not unique')
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            w = Path(tmp)
            shutil.copytree(ROOT / 'FormLang', w / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
            shutil.copy2(ROOT / 'form', w / 'form')
            (w / f).write_text(src.replace(old, new))
            r = subprocess.run(['./form', '--check', f], cwd=w, capture_output=True, text=True)
            m = re.search(r'declaration (\S+) failed', r.stdout + r.stderr)
            if r.returncode == 0 and not m or not m or m.group(1) != decl:
                raise SystemExit(f'{f}: mutant not rejected at {decl}')
        print(f'{f}: statement mutant rejected at {decl}')
main()
