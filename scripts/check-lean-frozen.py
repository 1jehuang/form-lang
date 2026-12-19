#!/usr/bin/env python3
"""Reject new or grown Lean. Lean is frozen legacy; new proofs go in Form.

The baseline lists every tracked .lean file with its sha256. Allowed changes:
deleting a file (after porting it to Form) or shrinking the baseline with
--prune. Adding a file or changing a file's contents fails. If Form cannot
express a proof, extend the Form checker instead (see AGENTS.md).
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / 'config/lean-frozen.sha256'


def current():
    names = subprocess.check_output(
        ['git', 'ls-files', '--cached', '--others', '--exclude-standard', '*.lean'],
        cwd=ROOT, text=True).split()
    return {n: sha256((ROOT / n).read_bytes()).hexdigest()
            for n in sorted(set(names)) if (ROOT / n).is_file()}


def load():
    rows = {}
    for line in BASELINE.read_text().splitlines():
        digest, name = line.split('  ', 1)
        rows[name] = digest
    return rows


def write(rows):
    BASELINE.write_text(''.join(f'{d}  {n}\n' for n, d in sorted(rows.items())))


def main(argv):
    now = current()
    if argv == ['--init']:
        if BASELINE.exists():
            raise SystemExit('baseline exists; it may only shrink (use --prune)')
        write(now)
        return 0
    base = load()
    if argv == ['--prune']:
        write({n: d for n, d in base.items() if n in now})
        return 0
    if argv:
        raise SystemExit('usage: check-lean-frozen.py [--prune]')
    added = sorted(set(now) - set(base))
    changed = sorted(n for n in now if n in base and now[n] != base[n])
    for n in added:
        print(f'new Lean file (write it in Form): {n}')
    for n in changed:
        print(f'frozen Lean file changed (port to Form instead): {n}')
    if added or changed:
        return 1
    print(f'Lean frozen: {len(now)} legacy files, {len(base) - len(now)} retired')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
