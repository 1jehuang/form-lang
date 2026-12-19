#!/usr/bin/env python3
"""Form replacement, in progress, for scripts/proof-witness/Audit.lean.

Roots are read mechanically from Audit.lean. scripts/form-audit-manifest.tsv
maps roots to Form theorems. For every mapped root this gate requires that
  - the root still exists in Audit.lean (no stale rows),
  - the Form file declares `theorem NAME` and `./form --check` reports
    `checked NAME`,
  - the file and its import closure contain no `%axiom` and no `sorry`.
It then prints coverage. Lake stays in check-service-proofs.sh until coverage
is 100%. `--self-test` runs two mutants: deleting a mapped theorem must fail
as missing, and altering a mapped statement must fail at that declaration."""
import os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent

def audit_roots():
    a = (ROOT / 'scripts/proof-witness/Audit.lean').read_text()
    return re.findall(r'``([A-Za-z0-9_.\']+)', a[a.index('let roots'):a.index('for name in roots')])

def manifest():
    rows = []
    for line in (ROOT / 'scripts/form-audit-manifest.tsv').read_text().splitlines():
        if line and not line.startswith('#'):
            rows.append(tuple(line.split('\t')))
    return rows

def closure(base, f, seen):
    if f in seen:
        return
    seen.add(f)
    for m in re.finditer(r'^import (\S+)', (base / f).read_text(), re.M):
        closure(base, f'FormLang/{m.group(1)}.form', seen)

def run(base):
    roots = set(audit_roots())
    rows = manifest()
    files = {}
    for lean, f, thm, st in rows:
        if st not in ('stmt-reviewed', 'alias-unreviewed', 'name-only'):
            raise SystemExit(f'bad status {st} for {lean}')
        if lean not in roots:
            raise SystemExit(f'stale manifest row: {lean} is not an Audit.lean root')
        files.setdefault(f, []).append(thm)
    seen = set()
    for f in files:
        closure(base, f, seen)
    for f in sorted(seen):
        t = (base / f).read_text()
        if re.search(r'%axiom\b|\bsorry\b', t):
            raise SystemExit(f'axiom or sorry in closure: {f}')
    for f, thms in files.items():
        src = (base / f).read_text()
        for t in thms:
            if not re.search(rf'^theorem {re.escape(t)}\b', src, re.M):
                raise SystemExit(f'missing theorem {t} in {f}')
        r = subprocess.run(['./form', '--check', f], cwd=base, capture_output=True, text=True)
        out = r.stdout + r.stderr
        m = re.search(r'declaration (\S+) failed', out)
        if r.returncode != 0 or m:
            raise SystemExit(f'check failed in {f} at {m.group(1) if m else "?"}')
        for t in thms:
            if f'checked {t} ' not in out:
                raise SystemExit(f'theorem {t} not reported checked in {f}')
    rev = sum(1 for r in rows if r[3] == 'stmt-reviewed')
    return len(rows), len(roots), rev

def mutant(edit):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        w = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', w / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
        shutil.copytree(ROOT / 'scripts', w / 'scripts', ignore=shutil.ignore_patterns('*.olean', '__pycache__'))
        shutil.copy2(ROOT / 'form', w / 'form')
        edit(w)
        try:
            run(w)
        except SystemExit as e:
            return str(e)
        return None

def main():
    n, total, rev = run(ROOT)
    print(f'Form audit: {n}/{total} Audit.lean roots mapped and checked ({100*n/total:.1f}%), {rev} stmt-reviewed, closure axiom- and sorry-free')
    if '--self-test' in sys.argv:
        F = 'FormLang/KServicePump.form'
        def delete(w):
            p = w / F
            p.write_text(p.read_text().replace('theorem poll_fits ', 'theorem kp_gone_poll_fits ', 1))
        msg = mutant(delete)
        if not msg or not msg.startswith('missing theorem poll_fits'):
            raise SystemExit(f'delete mutant not rejected as missing: {msg}')
        old = 'PFits s -> PFits (Drv_st (drive s fs)) :=\n  kpFLInd'
        def alter(w):
            p = w / F
            t = p.read_text()
            assert old in t
            p.write_text(t.replace(old, 'PFits s -> PFits s :=\n  kpFLInd', 1))
        msg = mutant(alter)
        if not msg or msg != f'check failed in {F} at drive_fits':
            raise SystemExit(f'statement mutant not rejected at drive_fits: {msg}')
        print('Form audit self-test: delete mutant missing, statement mutant rejected at drive_fits')

if __name__ == '__main__':
    main()
