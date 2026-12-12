#!/usr/bin/env bash
# Model and differential gate. No automatic tool installation or skipped probes.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/m4.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
lake build FormLang
lake env lean Audit.lean > "$work/audit" || { cat "$work/audit"; exit 1; }
python3 - "$work/audit" <<'PY'
import pathlib, re, sys
section = pathlib.Path('Audit.lean').read_text().split('-- M4:', 1)[1]
names = re.findall(r'^#print axioms (\S+)', section, re.M)
log = pathlib.Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in names:
    match = re.search(r"^'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", log, re.M)
    if not match or (match[1] and set(re.split(r',\s*', match[1])) - allowed):
        raise SystemExit(f'missing audit entry or unexpected axiom: {name}')
if not names:
    raise SystemExit('empty M4 audit')
print(f'M4: {len(names)} declarations checked for nonstandard axioms')
PY
python3 scripts/check-tso-rust.py
python3 scripts/tso-herd.py
bash scripts/x64-dec.sh "$work/decoder"
