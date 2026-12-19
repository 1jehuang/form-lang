#!/usr/bin/env python3
"""Gate for FormLang/KServicePump.form (Form port of Sys/KServicePump.lean).

Checks the file, requires the five Lean theorems (blocked, correct, refines,
poll_fits, drive_fits) plus the concrete instance, pins the instance DATA, and
runs a DATA mutant (two global and two tenant slots) that must be rejected at
kp_inst_rest because the second frame is then admitted too."""
import os, re, shutil, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
F = 'FormLang/KServicePump.form'
src = (ROOT / F).read_text()
for t in ('blocked', 'blocked_exec', 'correct', 'refines', 'poll_fits', 'drive_fits',
          'kp_inst_rest', 'kp_inst_out', 'kp_inst_slots'):
    if not re.search(rf'^theorem {t} ', src, re.M):
        raise SystemExit(f'missing theorem {t}')
DATA = 'def kpI0 : State := state k1 k1 nz (acc nz k2) (acc nz nz)'
if DATA not in src:
    raise SystemExit('instance DATA drift')
subprocess.run(['./form', '--check', F], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
mut = src.replace(DATA, 'def kpI0 : State := state k2 k2 nz (acc nz k2) (acc nz nz)', 1)
assert mut != src
with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    w = Path(tmp)
    shutil.copytree(ROOT / 'FormLang', w / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
    shutil.copy2(ROOT / 'form', w / 'form')
    (w / F).write_text(mut)
    r = subprocess.run(['./form', '--check', F], cwd=w, capture_output=True, text=True)
    out = r.stdout + r.stderr
    m = re.search(r'declaration (\w+) failed', out)
    if r.returncode == 0 or not m or m.group(1) != 'kp_inst_rest':
        raise SystemExit(f'KServicePump DATA mutant not rejected at kp_inst_rest: {out[-400:]}')
print(f'KServicePump.form checked; instance pinned; DATA mutant rejected at {m.group(1)}')
