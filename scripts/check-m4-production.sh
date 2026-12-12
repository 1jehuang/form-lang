#!/usr/bin/env bash
# Production correspondence requires a trusted framekernel checkout.
# Each check must run. Missing tools, kernel source drift and unsupported
# compiler layouts fail the gate rather than falling back to model results.
set -euo pipefail
cd "$(dirname "$0")/.."
export FRAMEKERNEL=$(realpath "${FRAMEKERNEL:-../rust-kernel}")
test -f "$FRAMEKERNEL/crates/hal/src/spinlock_plan.rs"
printf 'Framekernel checkout: %s\n' "$FRAMEKERNEL"
git -C "$FRAMEKERNEL" describe --always --dirty
scripts/check-m4.sh
python3 scripts/check-experiment-imports.py
scripts/check-m4-verus.sh
python3 scripts/check-m4-native.py
for name in boottime pool debt delivery reclaim bucket; do
    echo "M4: $name"
    python3 "scripts/check-tso-$name.py" "$FRAMEKERNEL"
done
python3 scripts/check-tso-retry.py
echo 'M4 production correspondence checks passed'
