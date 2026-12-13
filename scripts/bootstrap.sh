#!/usr/bin/env bash
# Lean-free development fixed point. --check-reference also checks Lean evidence.
set -euo pipefail
cd "$(dirname "$0")/.."
reference=false
if [[ ${1:-} == --check-reference ]]; then reference=true; shift; fi
if (( $# > 1 )) || [[ ${1:-} == -* ]]; then
  echo 'usage: bootstrap.sh [--check-reference] [output-directory]' >&2; exit 2
fi
if (( $# )); then
  mkdir -p "$1"
  O=$(mktemp -d "$1/build.XXXXXXXX")
else
  O=$(mktemp -d)
fi
trap 'rm -rf "$O"' EXIT
scripts/compile-image.sh bootstrap/pipeline.txt "$O/compiler2.bin"
digest=$(cat bootstrap/compiler.sha256)
[[ $digest =~ ^[0-9a-f]{64}$ ]] || { echo 'invalid compiler digest' >&2; exit 1; }
(cd "$O" && printf '%s  compiler2.bin\n' "$digest" | sha256sum --check)
python3 scripts/bootstrap-rebuild.py --text "$O/compiler2.bin" bootstrap/pipeline.txt "$O/compiler3.bin"
cmp "$O/compiler2.bin" "$O/compiler3.bin"
python3 scripts/bootstrap-rebuild.py --text "$O/compiler3.bin" bootstrap/stage1.txt "$O/stage2.bin"
digest=$(cat bootstrap/stage2.sha256)
[[ $digest =~ ^[0-9a-f]{64}$ ]] || { echo "invalid stage2 digest" >&2; exit 1; }
(cd "$O" && printf '%s  stage2.bin\n' "$digest" | sha256sum --check)
python3 scripts/bootstrap-rebuild.py "$O/stage2.bin" bootstrap/stage1.txt "$O/stage1.ser" "$O/stage3.bin"
cmp "$O/stage2.bin" "$O/stage3.bin"
if $reference; then
  python3 scripts/bootstrap-controls.py "$O/stage2.bin"
  python3 scripts/bootstrap-controls.py --text "$O/compiler3.bin"
  bash scripts/compiler-rejection.sh
  ref=$(mktemp -d "$O/reference.XXXXXXXX")
  lake exe bootstrap "$ref"
  lake build FormLang.Stage2.PrefixCheck FormLang.Stage2.SysCanonical FormLang.Sys.{CallBound,Data,Arena,Wp,WpCtl,ByteMem,Examples}
  lake env lean scripts/BootstrapAudit.lean
  lake env lean --run scripts/SysCanonical.lean
  python3 scripts/test-form-prefix.py "$O/compiler3.bin"
  cmp bootstrap/seed.elf "$ref/seed.elf"
  cmp bootstrap/stage1.txt "$ref/stage1.txt"
  cmp bootstrap/pipeline.txt "$ref/pipeline.txt"
  cmp "$O/compiler3.bin" "$ref/compiler.bin"
  cmp "$O/stage1.ser" "$ref/stage1.ser"
  cmp "$O/stage2.bin" "$ref/expected.bin"
  echo 'Reference: seed, text, serialized input, image and proof audit OK'
fi
(cd "$O" && sha256sum compiler2.bin compiler3.bin stage1.ser stage2.bin stage3.bin)
if (( $# )); then
  for f in "$O"/*; do mv -T "$f" "$1/${f##*/}"; done
fi
echo 'Development bootstrap: stage2 == stage3 (Form ISA, not release certification)'
