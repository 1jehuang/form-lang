#!/usr/bin/env python3
"""Form replacement, in progress, for scripts/proof-witness/Audit.lean.

Roots are read mechanically from Audit.lean. scripts/form-audit-manifest.tsv
maps roots to Form theorems. For every mapped root this gate requires that
  - the root still exists in Audit.lean (no stale rows),
  - the Form file declares `theorem NAME` and `./form --check` reports
    `checked NAME`,
  - the file and its import closure contain no `%axiom` and no `sorry`,
  - no mapped theorem depends on a kernel axiom (`%propext`, `%qsound`;
    the checker appends `axioms: ...` to its line) unless
    scripts/form-axiom-allow.tsv lists that file, theorem and axiom.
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

def axiom_allow(base):
    allow = set()
    p = base / 'scripts/form-axiom-allow.tsv'
    if p.exists():
        for line in p.read_text().splitlines():
            if line and not line.startswith('#'):
                f, thm, axs = line.split('\t')
                allow |= {(f, thm, a) for a in axs.split(',')}
    return allow

def axiom_violations(out, f, thms, allow):
    """Mapped theorems whose checked line names an axiom not allowed for them."""
    bad = []
    for t in thms:
        m = re.search(rf'^checked {re.escape(t)} by term axioms:((?: \S+)+)$', out, re.M)
        for a in (m.group(1).split() if m else []):
            if (f, t, a) not in allow:
                bad.append(f'{t} uses {a}')
    return bad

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
    allow = axiom_allow(base)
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
        r = subprocess.run([os.environ.get('FORM', './form'), '--check', f], cwd=base, capture_output=True, text=True)
        out = r.stdout + r.stderr
        m = re.search(r'declaration (\S+) failed', out)
        if r.returncode != 0 or m:
            raise SystemExit(f'check failed in {f} at {m.group(1) if m else "?"}')
        for t in thms:
            if f'checked {t} ' not in out:
                raise SystemExit(f'theorem {t} not reported checked in {f}')
        bad = axiom_violations(out, f, thms, allow)
        if bad:
            raise SystemExit(f'axiom not allowed in {f}: {", ".join(bad)}')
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
    print(f'Form audit: {n}/{total} Audit.lean roots mapped and checked ({100*n/total:.1f}%), {rev} stmt-reviewed, closure axiom- and sorry-free, no unlisted kernel axioms')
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
        # A mapped theorem that starts to depend on propext must fail.
        def use_axiom(w):
            p = w / F
            t = p.read_text().replace('theorem drive_fits ', 'theorem kp_was_drive_fits ', 1)
            p.write_text(t + '\ndef kpPropext : forall (a b : Prop), (a -> b) -> (b -> a) -> forall (P : Prop -> Prop), P a -> P b := %propext\n'
                         'theorem drive_fits : forall (a : Prop), a -> a by term fun (a : Prop) (h : a) => '
                         'kpPropext a a (fun (x : a) => x) (fun (x : a) => x) (fun (q : Prop) => q) h\n')
        msg = mutant(use_axiom)
        if msg != f'axiom not allowed in {F}: drive_fits uses propext':
            raise SystemExit(f'axiom mutant not rejected: {msg}')
        # Declaring the quotient constants alone is clean, but a mapped
        # theorem that uses Quot.sound must fail.
        Q = ('\ndef kpQ : forall (A : Type3), (A -> A -> Prop) -> Type3 := %quot\n'
             'def kpMk : forall (A : Type3) (r : A -> A -> Prop), A -> kpQ A r := %qmk\n'
             'def kpSound : forall (A : Type3) (r : A -> A -> Prop) (a b : A), r a b -> forall (P : kpQ A r -> Prop), P (kpMk A r a) -> P (kpMk A r b) := %qsound\n')
        def quot_clean(w):
            p = w / F
            p.write_text(p.read_text() + Q)
        msg = mutant(quot_clean)
        if msg:
            raise SystemExit(f'clean quotient declarations refused: {msg}')
        def use_sound(w):
            p = w / F
            t = p.read_text().replace('theorem drive_fits ', 'theorem kp_was_drive_fits ', 1)
            p.write_text(t + Q + 'theorem drive_fits : forall (a : Prop), a -> a by term fun (a : Prop) (h : a) => '
                         'kpSound Type2 (fun (x y : Type2) => a) Type1 Type1 h (fun (q : kpQ Type2 (fun (x y : Type2) => a)) => a) h\n')
        msg = mutant(use_sound)
        if msg != f'axiom not allowed in {F}: drive_fits uses Quot.sound':
            raise SystemExit(f'Quot.sound mutant not rejected: {msg}')
        print('Form audit self-test: delete mutant missing, statement mutant rejected at drive_fits, propext and Quot.sound mutants refused, clean quotient accepted')

if __name__ == '__main__':
    main()
