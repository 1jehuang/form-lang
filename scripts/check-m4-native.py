#!/usr/bin/env python3
"""Require every actual CMPXCHG/XADD tuple to be in Lean's exhaustive set."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=90)


cases = {'CasRace', 'CasSB', 'CasFailSB', 'XaddRace', 'XaddSB'}
output('lake', 'build', 'FormLang.Experiments.TsoHerd')
suite = output('lake', 'env', 'lean', '--run', 'FormLang/Experiments/TsoHerd.lean')
allowed = {}
for line in suite.splitlines():
    name, data = line.split(' ', 1)
    if name in cases:
        allowed[name] = set(map(tuple, json.loads(data)))
if allowed.keys() != cases or (2, 0, 0, 0) in allowed['XaddRace']:
    raise SystemExit('incomplete suite or impossible duplicate index accepted')
with tempfile.TemporaryDirectory() as d:
    exe = Path(d) / 'locked'
    output('rustc', '--edition=2021', '-O', 'scripts/m4/locked.rs', '-o', exe)
    counts = Counter()
    for row in output(exe).splitlines():
        name, *values = row.split()
        if tuple(map(int, values)) not in allowed[name]:
            raise SystemExit(f'unexpected native outcome: {row}')
        counts[name] += 1
    if counts != dict.fromkeys(cases, 1000):
        raise SystemExit(f'incomplete native samples: {counts}')
    print(f'{sum(counts.values())} native locked RMW samples admitted by Lean')
