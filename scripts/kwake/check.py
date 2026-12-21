#!/usr/bin/env python3
"""KWake wake vectors, checked in Form (port of legacy scripts/kwake/Check.lean).

FormLang/KWake.form proves kw_no_lost_wakeup and kw_dispatch (axiom-free:
Form has no axioms to import). FormLang/KWakeCheck.form decides the eight
machine vectors, including the two broken variants that must strand data.
A DATA mutant (send's wake flag 1 -> 0) must be rejected at kw_enqueue.
"""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NAMES = ['kw_no_lost_wakeup', 'kw_dispatch', 'kwc_main', 'kwc_empty', 'kwc_zero', 'kwc_full',
         'kwc_wrap', 'kwc_ready', 'kwc_nopub', 'kwc_split']


def check(root, form):
    return subprocess.run([str(ROOT / 'form'), '--check', str(root / 'FormLang' / form)],
                          capture_output=True, text=True, cwd=root)


def main():
    out = ''
    for form in ['KWake.form', 'KWakeCheck.form']:
        r = check(ROOT, form)
        if r.returncode:
            sys.exit(f'{form} failed: ' + (r.stdout + r.stderr)[-400:])
        out += r.stdout
    missing = [n for n in NAMES if f'checked {n} by term' not in out]
    if missing:
        sys.exit(f'kwake: not checked: {missing}')
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', t / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
        p = t / 'FormLang' / 'KWake.form'
        old = 'sseq kpSend (sifz three sskip (kwMark n rd one))'
        s = p.read_text()
        if s.count(old) != 1:
            sys.exit('kwake: mutant anchor missing')
        p.write_text(s.replace(old, old.replace('rd one', 'rd zero')))
        r = check(t, 'KWakeCheck.form')
        text = r.stdout + r.stderr
        if r.returncode == 0 or 'declaration kw_enqueue failed' not in text or 'failed type checking' not in text:
            sys.exit('kwake: DATA mutant (send wake flag 1->0) not rejected at kw_enqueue: ' + text[-300:])
    print('kwake: 8 Form vectors passed (2 negatives strand data); '
          'rejected DATA mutant send wake flag 1->0 at kw_enqueue')


if __name__ == '__main__':
    main()
