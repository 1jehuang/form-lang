#!/usr/bin/env python3
"""Rejection tests for scripts/check-linux-pin.py."""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GATE = [sys.executable, str(ROOT / 'scripts/check-linux-pin.py')]
linux = ROOT / 'bootstrap/linux.form'
src = linux.read_text()
assert subprocess.run(GATE + [str(linux)], capture_output=True).returncode == 0, 'gate rejects linux.form'
with tempfile.TemporaryDirectory() as d:
    mut = Path(d) / 'linux.form'
    text = src.replace('base = 2097152', 'base = 2097153', 1)
    assert text != src
    mut.write_text(text)
    # Pins taken from the unedited source: an edit without regeneration.
    r = subprocess.run(GATE + ['--pins-from', str(linux), str(mut)], capture_output=True, text=True)
    assert r.returncode != 0 and 'pin rejected' in r.stderr, r.stderr
    # Regenerated pins accept the edited source.
    assert subprocess.run(GATE + [str(mut)], capture_output=True).returncode == 0
    # The shipped host's module 17 rows must equal the pinned rows: pin the
    # edited source against the real host and expect a row mismatch.
    r = subprocess.run(GATE + ['--host', str(ROOT / 'form'), str(mut)], capture_output=True, text=True)
    assert r.returncode != 0 and 'shipped module 17 rows differ' in r.stderr, r.stderr
assert subprocess.run(GATE + ['--host', str(ROOT / 'form'), str(linux)], capture_output=True).returncode == 0
print('check-linux-pin: stale pin and shipped-row mismatch rejected, real pins accepted')
