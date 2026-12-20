#!/usr/bin/env python3
"""Gate for FormLang/KBootPagesExact.form (port of Sys/KBootPages.lean): check, pin the
table literals, and a mutant that must be rejected."""
import os, re, shutil, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
F = 'FormLang/KBootPagesExact.form'
src = (ROOT / F).read_text()
def lit(name):
    e = re.search(rf'^def {name} : N := (.*)$', src, re.M).group(1)
    return sum(int(b) << i for i, b in enumerate(re.findall(r'n([01])', e)))
for name, want in [('kb259', 259), ('kb269', 269), ('kb257', 257), ('kb131', 131), ('kb400083', 0x400083), ('kb600083', 0x600083),
                   ('kb200005', 0x200005), ('kb18000', 0x18000), ('kb200000', 0x200000), ('kb201000', 0x201000), ('kb512', 512)]:
    if lit(name) != want:
        raise SystemExit(f'{name} literal drift: {lit(name)} != {want}')
for t in ('theorem checked ', 'theorem confinement ', 'theorem no_cross ', 'theorem linked_no_cross '):
    if t not in src:
        raise SystemExit(f'missing {t}')
subprocess.run(['./form', '--check', F], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
# Mutant: shrink each tenant's private window by one page; the second data page must escape it.
old = '(Lt p (mul (add (kroot t) six) kP))'
mut = src.replace(old, '(Lt p (mul (add (kroot t) five) kP))', 1)
assert mut != src
with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    w = Path(tmp)
    shutil.copytree(ROOT / 'FormLang', w / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
    shutil.copy2(ROOT / 'form', w / 'form')
    (w / F).write_text(mut)
    r = subprocess.run(['./form', '--check', F], cwd=w, capture_output=True, text=True)
    out = r.stdout + r.stderr
    m = re.search(r'declaration (\w+) failed', out)
    if r.returncode == 0 or not m or m.group(1) != 'leaf_priv':
        raise SystemExit('KBootPagesExact mutant not rejected')
print(f'KBootPagesExact.form checked; literals pinned; mutant rejected at {m.group(1)}')
