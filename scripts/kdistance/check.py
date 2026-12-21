#!/usr/bin/env python3
"""KDistance Hamming vectors, checked in Form (port of legacy scripts/kdistance/Check.lean).

FormLang/KDistance.form proves kd_exact_distance and kd_no_wrap: the guest
bitset engine returns the exact Hamming distance (no mod-256 wrap) for equal
length inputs of at most 31 bytes. FormLang/KDistanceCheck.form decides five
request vectors plus rejections, and derives each engine result from the
proved theorems (kd_run0..4). OPEN in Form: charged/returned/isolated and
X64DistanceResume (need X64GuestLow/X64GuestResume ports).
A DATA mutant (xor of 0,1 bits yields 1) must be rejected at kd_xor_step.
"""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NAMES = ['kd_tb_xor', 'kd_mismatches', 'kd_cost', 'kd_fits', 'kd_no_wrap', 'kd_exact_distance',
         'kd_engine', 'kd_reject'] + [f'kd_{k}{i}' for k in ('vec', 'run') for i in range(5)]
OLD = '(n0 a) (fun (b : N) (s : N) => n0 (r b))'
NEW = '(n0 a) (fun (b : N) (s : N) => n1 (r b))'


def check(root, form):
    return subprocess.run([str(ROOT / 'form'), '--check', str(root / 'FormLang' / form)],
                          capture_output=True, text=True, cwd=root)


def main():
    out = ''
    for form in ['KDistance.form', 'KDistanceCheck.form']:
        r = check(ROOT, form)
        if r.returncode:
            sys.exit(f'{form} failed: ' + (r.stdout + r.stderr)[-400:])
        out += r.stdout
    missing = [n for n in NAMES if f'checked {n} by term' not in out]
    if missing:
        sys.exit(f'kdistance: not checked: {missing}')
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', t / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
        p = t / 'FormLang' / 'KDistance.form'
        s = p.read_text()
        if s.count(OLD) != 1:
            sys.exit('kdistance: mutant anchor missing')
        p.write_text(s.replace(OLD, NEW))
        r = check(t, 'KDistanceCheck.form')
        text = r.stdout + r.stderr
        if r.returncode == 0 or 'declaration kd_xor_step failed' not in text or 'failed type checking' not in text:
            sys.exit('kdistance: DATA mutant (xor 0^1 -> 1) not rejected at kd_xor_step: ' + text[-300:])
    print('kdistance: 5 Form vectors passed, engine results proved exact; '
          'rejected DATA mutant xor 0^1 -> 1 at kd_xor_step')


if __name__ == '__main__':
    main()
