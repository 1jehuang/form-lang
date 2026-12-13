#!/usr/bin/env bash
# Run the reviewed original on AVX-512, or request its AVX2 adaptation explicitly.
set -euo pipefail
mode=${1:?usage: run.sh original|avx2 SOURCE.rs INPUT [INPUT...]}
src=$(realpath "${2:?expected Rust source}")
shift 2
(( $# > 0 )) || exit 2
files=()
for f in "$@"; do files+=("$(realpath "$f")"); done
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
p=experiments/levenshtein
s=$p/stacked
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/stacked.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
# Reject unknown code before compiling it. Never execute an incompatible binary.
python3 "$s/avx2.py" "$src" > "$d/port.rs"
case "$mode" in
  original) features='avx512f avx512bw avx512vbmi avx512vbmi2 avx512vpopcntdq'; label='Rust original AVX-512';;
  avx2) features=avx2; label='Rust stacked AVX2 port'; src="$d/port.rs";;
  *) exit 2;;
esac
cfg=$(rustc --print cfg -C target-cpu=native)
for feature in $features; do
  grep -qx "target_feature=\"$feature\"" <<<"$cfg" || { echo "CPU missing $feature" >&2; exit 77; }
done
rustc --edition=2021 --crate-name stacked -O -C target-cpu=native --crate-type=staticlib "$src" -o "$d/libstack.a"
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run "$p/Emit.lean" "$d"
sed '/^int main(/,$d' "$p/bench.cpp" > "$d/form_driver.hpp"
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -I"$p" -I"$d" -DRUST_LABEL="\"$label\"" \
  "$s/compare.cpp" "$p/matrix/scalar.s" "$d"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s,libstack.a} \
  -Wl,-z,noexecstack -ldl -lpthread -o "$d/bench"
args=()
for i in "${!files[@]}"; do args+=(--ro-bind "${files[i]}" "/input$i"); done
inputs=()
for i in "${!files[@]}"; do inputs+=("/input$i"); done
bwrap --unshare-all --die-with-parent --clearenv --ro-bind /usr /usr --symlink usr/lib /lib \
  --symlink usr/lib /lib64 --ro-bind "$d/bench" /bench "${args[@]}" -- /bench "${inputs[@]}"
