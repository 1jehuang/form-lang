#!/usr/bin/env bash
# Model and differential gate. No automatic tool installation or skipped probes.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/m4.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
lake build FormLang FormLang.Sys.TsoRepair
lake env lean scripts/TsoControlFence.lean
lake env lean scripts/X64TsoCfg.lean
lake env lean scripts/X64GuardTrace.lean
lake env lean Audit.lean > "$work/audit" || { cat "$work/audit"; exit 1; }
lake env lean --run scripts/M4Repair.lean "$work" >> "$work/audit" || { cat "$work/audit"; exit 1; }
python3 - "$work/audit" <<'PY'
import pathlib, re, sys
section = pathlib.Path('Audit.lean').read_text().split('-- M4:', 1)[1]
section += '\n' + pathlib.Path('scripts/M4Repair.lean').read_text()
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
for sample in hazard alias clobber explicit twice; do
    objdump -D -b binary -m i386:x86-64 --no-show-raw-insn "$work/$sample" > "$work/dis"
    ops=$(awk '/^[[:space:]]*[0-9a-f]+:/ {print $2}' "$work/dis" | paste -sd ' ')
    case "$sample" in
        hazard) expected='lea mov mfence lea mov' ;;
        alias) expected='lea mov lea mov' ;;
        clobber) expected='lea mov movabs mfence lea mov' ;;
        explicit) expected='movabs movabs movabs lea mov mfence lea mov' ;;
        twice) expected='lea mov lea mov lea mov lea mov mfence lea mov lea mov lea mov lea mov' ;;
    esac
    [[ $ops == "$expected" ]] || { cat "$work/dis"; exit 1; }
    echo "M4 compiled Sys $sample: $ops"
done
python3 scripts/check-tso-rust.py
python3 scripts/tso-herd.py
bash scripts/x64-dec.sh "$work/decoder"
