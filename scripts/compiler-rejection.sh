#!/usr/bin/env bash
# Exercise rejection inside the actual RV64 seed, not in a reference parser.
set -euo pipefail
cd "$(dirname "$0")/.."
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/compiler-rejection.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
seed=${1:-bootstrap/native.elf}
printf 'A 0\n' > "$d/input"
scripts/compile-image.sh --unverified "$d/input" "$d/out" "$seed"
test -f "$d/out" && test ! -s "$d/out"
for source in 'F F' 'F0'; do
    printf '%s\n' "$source" > "$d/input"
    printf 'preserve existing output on failure' > "$d/out"
    status=0
    scripts/compile-image.sh --unverified "$d/input" "$d/out" "$seed" > "$d/log" 2>&1 || status=$?
    if [[ $status == 0 ]] || ! grep -Fq 'invalid compiler output cursor' "$d/log"; then
        cat "$d/log" >&2
        echo 'native compiler failed to reject trailing input' >&2
        exit 1
    fi
    [[ $(cat "$d/out") == 'preserve existing output on failure' ]]
    printf 'Native compiler rejected %q without publishing output\n' "$source"
done
