#!/usr/bin/env bash
# Release path. Compilation alone produces only a development image.
set -euo pipefail
if (( $# < 4 || $# > 5 )); then
  echo 'usage: scripts/build.sh SRC OUT form-isa/TASK/TIMING-PROFILE MODULE.certificate [SEED]' >&2
  echo 'For an uncertified development image use scripts/compile-image.sh instead.' >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
profile=$3
[[ $profile == form-isa/* ]] || { echo 'release refused: profile not for the Form ISA image format' >&2; exit 2; }
python3 -c 'import json,sys; sys.exit(0 if sys.argv[1] in json.load(open(sys.argv[2])) else "release refused: no approved timing policy for " + sys.argv[1])' "$profile" "$root/config/runtime-policies.json"
stage=$(mktemp -d); trap 'rm -rf "$stage"' EXIT
"$root/scripts/compile-image.sh" "$1" "$stage/program.bin" "${5:-$root/bootstrap/native.elf}"
"$root/scripts/release-runtime.py" "$stage/program.bin" "$2" --profile "$profile" --certificate "$4"
