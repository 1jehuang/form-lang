#!/usr/bin/env bash
# Build for the same native target as the C++ harness, never assume AVX2 implies GFNI.
set -euo pipefail
defines=$(g++ -march=native -dM -E -x c++ /dev/null)
[[ $defines == *'__AVX2__'* ]] || { echo 'AVX2 required' >&2; exit 1; }
if [[ $defines == *'__GFNI__'* ]]; then
  set -- "${1:-3}" "${2:-4}" gfni
fi
exec lake env lean --run FormLang/Experiments/Utf8.lean "$@"
