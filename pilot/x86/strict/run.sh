#!/usr/bin/env bash
# Build a linked ELF remotely, certify and time that same file locally.
set -euo pipefail
cd "$(dirname "$0")/../../.."
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'requires Linux x86-64' >&2; exit 1; }
strict=pilot/x86/strict
lake build FormLang.Experiments.StrictX86Sum
bytes=$(lake env lean --run pilot/x86/emit_strict_sum.lean)
# Hosted mirroring excludes gitignored files. Keep this generated input visible
# only for the duration of the build, without replacing a user's existing file.
inc=$strict/src/emitted.inc
( set -o noclobber; : > "$inc" ) || exit 1
trap 'rm -f "$inc"' EXIT
python3 - "$inc" "$bytes" <<'PY'
import pathlib, sys
s = sys.argv[2].split()
if not s or not all(x.isascii() and x.isdecimal() and 0 <= int(x) < 256 for x in s):
    sys.exit('expected whitespace-separated decimal bytes from Lean')
pathlib.Path(sys.argv[1]).write_text('.byte ' + ','.join(str(int(x)) for x in s) + '\n')
PY
(cd "$strict" && justrust build --remote --release --locked)
elf=$strict/target/release/form-strict-sum
python3 pilot/x86/check_contract.py "$elf" form_strict_sum
nm -S "$elf" | awk '$4 == "rust_sum" || $4 == "form_strict_sum"'
for symbol in form_strict_sum rust_sum; do objdump -d -Mintel --disassemble="$symbol" "$elf"; done
cpu=${CPU:-$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')}
echo "Benchmark pinned to CPU $cpu"
taskset -c "$cpu" "$elf"
