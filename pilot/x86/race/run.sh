#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$here/../../.."
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'requires Linux x86-64' >&2; exit 1; }
grep -qw avx2 /proc/cpuinfo || { echo 'this benchmark requires AVX2' >&2; exit 1; }
lake build FormLang.Experiments.AvxRaceEmitter FormLang.Experiments.VectorSumRace FormLang.Experiments.AlignedSumRace FormLang.Experiments.AvxRaceSemantics FormLang.Experiments.X86SliceSumFn
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
lake env lean --run pilot/x86/race/emit.lean > "$work/emitted.S"
cmp "$here/form-fixed.inc" "$work/emitted.S"
lake env lean --run pilot/x86/race/emit_aligned.lean > "$work/peeled.S"
cmp "$here/form-peeled.inc" "$work/peeled.S"
lake env lean --run pilot/x86/race/emit_dispatch.lean > "$work/dispatch.S"
cmp "$here/form-dispatch.inc" "$work/dispatch.S"
(cd "$here" && justrust build --release --locked)
elf=$here/target/release/form-sum-race
# Independently assemble and compare the entire generated leaf with the Rust-linked symbol.
(echo '.intel_syntax noprefix'; cat "$work/emitted.S" "$work/peeled.S" "$work/dispatch.S") | cc -x assembler -nostdlib -no-pie -Wl,-e,form_fixed_sum -o "$work/reference" -
PYTHONDONTWRITEBYTECODE=1 python3 - "$elf" "$work/reference" <<'PY'
import hashlib,sys
from pathlib import Path
sys.path.insert(0,'pilot/x86')
from check_bytes import extract
for name in ('form_fixed_sum','form_aligned_sum','form_race_sum'):
    b=[extract(Path(p).read_bytes(),name,expected_size=None) for p in sys.argv[1:]]
    assert b[0]==b[1], 'linked machine code differs from FormLang emission'
    print(f'{name}: {len(b[0])} bytes, SHA-256 {hashlib.sha256(b[0]).hexdigest()}')
PY
for name in rust_fixed rust_dynamic; do
  objdump -d -Mintel --disassemble="$name" "$elf" > "$work/$name.dis"
  grep -Eq 'vpaddq.*ymm' "$work/$name.dis" || { echo "Rust AVX2 baseline missing: $name" >&2; exit 1; }
done
cpu=${CPU:-$(python3 -c 'import os;print(min(os.sched_getaffinity(0)))')}
echo "Local CPU $cpu; both Rust baselines use AVX2"
taskset -c "$cpu" "$elf"
