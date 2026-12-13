#!/usr/bin/env bash
# Usage: run.sh DIRECTORY_WITH_EMIT_OUTPUT INPUT...
set -euo pipefail
a=$(realpath "$1")
shift
: "${1:?pass at least one input file}"
src=$(dirname "$(realpath "$0")")
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/packing.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
rev=04a5b08a9f15a51e8b425cb05b25aedbab263a7f
git -C "$src" show e0bacff:experiments/levenshtein/packing/packing.hpp > "$d/packing.hpp"
for f in bench.cpp symmetry/cyclic.hpp intrinsics.hpp matrix/scalar.s; do
  git -C "$src" show "$rev:experiments/levenshtein/$f" > "$d/${f##*/}"
done
# Add an experimental dispatch to a scratch copy only.
python3 - "$src" "$d" "$a/native.s" <<'PY'
from pathlib import Path
import sys
src, dst, native = map(Path, sys.argv[1:])
bench = (dst/'bench.cpp').read_text().split('int main(')[0]
anchor = 'const size_t left = w.size()-i;'
if bench.count(anchor) != 1:
    raise SystemExit('expected one ring dispatch in bench.cpp')
bench = bench.replace('#include "symmetry/cyclic.hpp"', '#include "cyclic.hpp"\n#include "packing.hpp"')
bench = bench.replace(anchor, anchor + """
      if constexpr (ring == Ring::packed) {
        if (left == 9 && w[i].size() == w.back().size() && w[i].size() >= 512) {
          packed9(w,i,out,carry.data());
          break;
        }
      }""")
cyclic = (dst/'cyclic.hpp').read_text()
(dst/'cyclic.hpp').write_text(cyclic.replace('automatic, force','automatic, packed, force'))
(dst/'bench.cpp').write_text(bench + (src/'main.cpp').read_text())

# Clone the emitted triples. Only change profile stride and stream offsets.
asm = native.read_text()
(dst/'native.s').write_text(asm.split('# overlapping windows')[0])
windows = ['.intel_syntax noprefix', '.text']
for suffix in ('first_last', 'first', 'next', 'next_last'):
    name = 'triple_' + suffix
    start = asm.index('.globl ' + name + '\n')
    body = asm[start:asm.index('\nret', start)]
    if body.count('shl eax, 5') != 3 or body.count('[rdx+rax]') != 3:
        raise SystemExit(f'unexpected profile accesses in {name}')
    body = body.replace(name, 'windows_' + suffix).replace('shl eax, 5', 'shl eax, 6')
    a, b, c, d = body.split('[rdx+rax]')
    windows.extend(['.p2align 5', f'{a}[rdx+rax]{b}[rdx+rax+8]{c}[rdx+rax+16]{d}', 'ret'])
(dst/'windows.s').write_text('\n'.join(windows) + '\n')
PY
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  -I"$src" "$d/bench.cpp" "$d/scalar.s" \
  "$a"/{asm_row.o,sys_row.o,sys_simd.s,asm_simd.s} "$d/native.s" "$d/windows.s" -o "$d/bench"
"$d/bench" "$@"
