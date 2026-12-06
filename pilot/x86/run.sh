#!/usr/bin/env bash
# Build through justrust, then run the returned Linux x86-64 ELF locally.
set -euo pipefail
command -v lake >/dev/null || { echo "Add the Lean toolchain (usually ~/.elan/bin) to PATH" >&2; exit 1; }
cd "$(dirname "$0")"
root=$PWD
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'requires Linux x86-64' >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
(cd ../.. && lake build FormLang.Experiments.X86SliceSumFn FormLang.Experiments.X86CopyFn && lake env lean --run pilot/x86/emit_native.lean > "$tmp/checked.S")
cmp "$tmp/checked.S" native/src/checked.S
cd native
justrust build --release --features frame4097
cp target/release/form-x86-native "$tmp/mutant"
if "$tmp/mutant" >"$tmp/canary" 2>&1; then echo 'mutant escaped canary' >&2; exit 1; fi
grep -F 'frame payload or canary changed' "$tmp/canary"
if python3 ../check_bytes.py "$tmp/mutant" >"$tmp/proof" 2>&1; then echo 'mutant certified' >&2; exit 1; fi
grep -F 'Lean rejected' "$tmp/proof" || { cat "$tmp/proof" >&2; exit 1; }
justrust build --release
python3 ../check_contract.py target/release/form-x86-native form_sum
python3 ../check_contract.py target/release/form-x86-native form_sum_pair
# Copy is a correctness-only control, not a release-grade declaration.
python3 ../check_bytes.py target/release/form-x86-native
if python3 ../check_contract.py target/release/form-x86-native form_copy >"$tmp/grade" 2>&1; then
  echo 'evidence-only copy unexpectedly received a full certificate' >&2; exit 1
fi
grep -F 'FnEvidence' "$tmp/grade"
cpu=${CPU:-$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')}
echo "Benchmark pinned to CPU $cpu"
taskset -c "$cpu" target/release/form-x86-native
cd "$root/trials"
for flags in first first,assembly '' assembly; do
  echo "Author trial features: ${flags:-default}"
  justrust build --release --features "$flags"
  target/release/frame-author-trial
done
