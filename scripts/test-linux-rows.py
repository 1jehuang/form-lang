#!/usr/bin/env python3
"""Rejection tests for scripts/check-linux-rows.py."""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GATE = [sys.executable, str(ROOT / 'scripts/check-linux-rows.py')]


def run(path):
    return subprocess.run(GATE + [str(path)], capture_output=True, text=True).returncode


src = (ROOT / 'bootstrap/linux.form').read_text()
assert run(ROOT / 'bootstrap/linux.form') == 0, 'gate rejects the real linux.form'
with tempfile.TemporaryDirectory() as d:
    cases = {
        'changed template': src.replace('19572715727888143 +', '19572715727888144 +', 1),
        'changed short NOP word': src.replace('8658703', '8658704'),
        'new unmodelled template': src + '\n# 123456789012345\n',
    }
    for name, text in cases.items():
        assert text != src, name
        p = Path(d) / 'linux.form'
        p.write_text(text)
        assert run(p) != 0, f'gate accepted mutant: {name}'
print('check-linux-rows: 3 mutants rejected')
