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
DATA = '''def kpI0 : State := state k1 k1 nz (acc nz sp_k2) (acc nz nz)
def kpIF : Frame := frameMk nz bsNil
def kpIL : spFL := flCons kpIF (flCons kpIF flNil)'''
if src.count(DATA) != 1:
    raise SystemExit('instance DATA drift')
mut = src.replace(DATA, DATA.replace('state k1 k1', 'state sp_k2 sp_k2'))
with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    w = Path(tmp)
    subprocess.run([ROOT / 'form', '--check', ROOT / F], cwd=w, env={'PATH': ''}, check=True,
                   stdout=subprocess.DEVNULL, timeout=120)
    shutil.copytree(ROOT / 'FormLang', w / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
    (w / F).write_text(mut)
    r = subprocess.run([ROOT / 'form', '--check', F], cwd=w, env={'PATH': ''},
                       capture_output=True, text=True, timeout=120)
    if r.returncode != 1 or 'declaration kp_inst_rest failed type checking' not in r.stderr:
        raise SystemExit(f'KServicePump DATA mutant not rejected at kp_inst_rest: {r.stderr[-400:]}')
print('KServicePump.form checked, instance pinned, DATA mutant rejected at kp_inst_rest')
