#!/usr/bin/env python3
"""Check KBootPagesExact, its table literals and the private window boundary."""
import os, re, shutil, subprocess, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
F = 'FormLang/KBootPagesExact.form'
LITERALS = [('kb259', 259), ('kb269', 269), ('kb257', 257), ('kb131', 131),
            ('kb400083', 0x400083), ('kb600083', 0x600083), ('kb200005', 0x200005),
            ('kb18000', 0x18000), ('kb200000', 0x200000), ('kb201000', 0x201000), ('kb512', 512)]


def binary(n):
    return 'nz' if not n else f'(n{n % 2} {binary(n // 2)})'


def check(w, root, failure=None):
    r = subprocess.run([ROOT / 'form', '--check', root], cwd=w, env={'PATH': ''},
                       capture_output=True, text=True, timeout=120)
    if failure is None:
        if r.returncode:
            raise SystemExit(r.stderr or r.stdout or f'{root} failed: {r.returncode}')
    elif r.returncode != 1 or f'declaration {failure} failed type checking' not in r.stderr:
        raise SystemExit(f'expected type failure at {failure}: {r.stderr[-500:]}')


def snapshot(w):
    lib = w / 'FormLang'
    lib.mkdir(parents=True)
    for source in (ROOT / 'FormLang').glob('*.form'):
        shutil.copyfile(source, lib / source.name)
    return lib


with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    w = Path(tmp)
    lib = snapshot(w)
    src = (w / F).read_text()
    for t in ('checked', 'confinement', 'no_cross', 'linked_no_cross'):
        if not re.search(rf'^theorem {t} ', src, re.M):
            raise SystemExit(f'missing theorem {t}')
    check(w, F)
    witness = lib / 'PagePins.form'
    witness.write_text('import KBootPagesExact\n' + ''.join(
        f'theorem pin_{name} : Eq N {name} {binary(value)} := eq_refl {name}\n'
        for name, value in LITERALS))
    check(w, witness)

    # A five-page upper bound excludes the second data page.
    mutant = w / 'shrink'
    tenant = snapshot(mutant) / 'KBootTenant.form'
    text = tenant.read_text()
    old = '(Lt p (mul (add (kroot t) six) kP))'
    if text.count(old) != 1:
        raise SystemExit('privateByte bound drift')
    tenant.write_text(text.replace(old, old.replace('six', 'five')))
    check(mutant, F, 'leaf_priv')
    drift = w / "drift"
    base = snapshot(drift) / "KBootPagesBase.form"
    text = base.read_text()
    base.write_text(text.replace("def kb257 : N := (n1", "def kb257 : N := (n0", 1))
    pins = base.with_name(witness.name)
    shutil.copyfile(witness, pins)
    check(drift, pins, "pin_kb257")
print('KBootPagesExact.form checked; literals pinned; mutant rejected at leaf_priv')
