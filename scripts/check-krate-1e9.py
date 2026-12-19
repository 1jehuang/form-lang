#!/usr/bin/env python3
"""Gate for FormLang/KResidentRateBucket1e9.form: check, pin literal to 1e9, mutant."""
import os, re, shutil, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
F = 'FormLang/KResidentRateBucket1e9.form'
src = (ROOT / F).read_text()
lit = re.search(r'^def P1e9 : N := (.*)$', src, re.M).group(1)
bits = re.findall(r'n([01])', lit)
v = sum(int(b) << i for i, b in enumerate(bits))
if v != 1_000_000_000 or not lit.replace(' ', '').endswith('nz' + ')' * len(bits)):
    raise SystemExit(f'P1e9 literal is {v}, not 1e9')
subprocess.run(['./form', '--check', F], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
# Mutant: P1e9 = 1e9 + 1 (low bit set); period_pos's bitwise proof must no longer fit.
mut = src.replace('def P1e9 : N := (n0 ', 'def P1e9 : N := (n1 ', 1)
assert mut != src
with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    w = Path(tmp)
    shutil.copytree(ROOT / 'FormLang', w / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
    shutil.copy2(ROOT / 'form', w / 'form')
    (w / F).write_text(mut)
    r = subprocess.run(['./form', '--check', F], cwd=w, capture_output=True, text=True)
    if r.returncode == 0 or 'declaration period_pos failed' not in r.stdout + r.stderr:
        raise SystemExit('KResidentRateBucket1e9 mutant not rejected at period_pos')
print('KResidentRateBucket1e9.form checked; literal = 1e9; mutant rejected at period_pos')
