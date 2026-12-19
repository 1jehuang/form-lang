#!/usr/bin/env python3
"""Gate for FormLang/KBootPages.form (Form port of Sys/KBootPages.lean, no lake).

Checks the module, then confirms that a page table mapping tenant a's slot to
its peer-adjacent frame (root + 6) is rejected at the leaf decision lfa."""
import os, shutil, subprocess, tempfile, time
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
F = 'FormLang/KBootPages.form'
src = (ROOT / F).read_text()
t0 = time.time()
subprocess.run(['./form', '--check', F], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
dt = time.time() - t0
old = '(nadd H63 (pte (nadd (root t) L4)))'
assert src.count(old) == 1
mut = src.replace(old, '(nadd H63 (pte (nadd (root t) L6)))')
with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    w = Path(tmp)
    shutil.copytree(ROOT / 'FormLang', w / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
    shutil.copy2(ROOT / 'form', w / 'form')
    (w / F).write_text(mut)
    r = subprocess.run(['./form', '--check', F], cwd=w, capture_output=True, text=True)
    if r.returncode == 0 or 'declaration lfa failed' not in r.stdout + r.stderr:
        raise SystemExit('KBootPages mutant not rejected at lfa')
print(f'KBootPages.form checked ({dt:.1f}s); confinement/no_cross/linked_no_cross; mutant rejected at lfa')
