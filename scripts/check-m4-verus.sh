#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
kernel=${FRAMEKERNEL:-../rust-kernel}
verus=${VERUS:-$(command -v verus || echo "$HOME/.local/share/verus/verus-x86-linux/verus")}
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/m4verus.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cp "$kernel/crates/hal/src/spinlock_plan.rs" "$work/"
cp scripts/m4/spin_projection.rs "$work/"
"$verus" --triggers-mode silent "$work/spin_projection.rs"
# A failed weak CAS must not be treated as an acquisition. Require a proof
# failure, not just a non-zero exit (e.g. a missing verifier or parse error).
sed 's/s.word || !sp/s.word || sp/' "$work/spin_projection.rs" > "$work/mutant.rs"
if "$verus" --triggers-mode silent "$work/mutant.rs" > "$work/control" 2>&1 || ! grep -q 'postcondition not satisfied' "$work/control"; then
    cat "$work/control"; exit 1
fi
echo 'Verus projection: spurious CAS mutant rejected'
