#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ $(uname -m) == x86_64 ]]
# Form: transition_spec and the reference image proof kaEmit_sound.
./form --check FormLang/KAdmission.form >/dev/null
./form --check FormLang/KAdmissionEmit.form >/dev/null
./form --check FormLang/KAdmissionSafe.form >/dev/null
# A wrong word in the reference table must break the image proof.
mut=$(mktemp -d)
cp FormLang/*.form "$mut/"
from='^\(def kaWes0_0 : WEL := (wcons (wk kaC0) (wcons (wk kaC17) (wcons (wk kaC\)60'
grep -q "$from" "$mut/KAdmissionEmit.form"
sed -i "s/$from/\117/" "$mut/KAdmissionEmit.form"
if ./form --check "$mut/KAdmissionEmit.form" >"$mut/log" 2>&1; then exit 1; fi
grep -Fq 'declaration kaimg_g failed type checking' "$mut/log"
rm -rf -- "$mut"
# Legacy Lean cross-check, OPEN in Form: machine_safe, reject (KAdmission.lean),
# arena_bounds, transition_homed (KAdmissionX64.lean) and the interpreter run.
lake build FormLang.Sys.KAdmissionX64
lake env lean --run scripts/kadmission.lean
out=$(mktemp -d scripts/kadmission/check.XXXXXXXX)
trap 'rm -rf -- "$out"' EXIT

reject() {
  local reason=$1
  shift
  if "$@" >"$out/error" 2>&1; then
    echo "unexpected success: $*" >&2
    exit 1
  fi
  grep -Fq "$reason" "$out/error" || { cat "$out/error" >&2; exit 1; }
}

mkdir "$out/reference"
tenants=(0 12345 65535)
reference=(python3 -B scripts/kadmission/reference.py "$out/reference")
producer=(python3 -B scripts/kadmission/objects.py "$out")
reject 'invalid tenant' "${reference[@]}" 0x1
reject 'tenant out of range' "${reference[@]}" 65536
"${reference[@]}" "${tenants[@]}"
# Legacy Lean cross-check (OPEN in Form: the x64 relocatable writer
# admissionObject). Only its .o files are used, and its images must equal
# the Form-evaluated ones byte for byte.
mkdir "$out/legacy"
lake env lean --run scripts/kadmission/emit.lean "$out/legacy" "${tenants[@]}"
for bin in "$out"/reference/*.bin; do
  cmp "$bin" "$out/legacy/${bin##*/}"
done
mv "$out"/legacy/*.o "$out/reference/"

# Validate the entire request before writing any sources or objects.
for bad in '' -1 +1 1_0 0x1; do
  reject 'invalid tenant' "${producer[@]}" 0 "$bad"
done
reject 'tenant out of range' "${producer[@]}" 0 65536
"${producer[@]}" "${tenants[@]}"
for expected in "$out"/reference/*.o; do
  cmp "$expected" "$out/${expected##*/}"
done

# Run the same producer with a private template assigning tenant 0's slot
# to tenant 1. Require the image proof to fail, not a syntax error or fallback.
wrong=$out/wrong-owner
mkdir "$wrong"
ln -s ../reference "$wrong/reference"
cp scripts/kadmission/objects.py "$wrong/"
sed 's/{owner}/68/' scripts/kadmission/transition.form.in >"$wrong/transition.form.in"
reject 'declaration fixture_image failed type checking' env PYTHONPATH=scripts \
  python3 -B "$wrong/objects.py" "$wrong" 0
! compgen -G "$wrong/*.o" >/dev/null || exit 1
echo 'KAdmission Form objects matched full references, wrong owner rejected'

cc -nostdlib -shared -Wl,-z,noexecstack,-z,defs -o "$out/test.so" "$out"/kadmission_*.o
python3 scripts/kadmission/native.py "$out/test.so"
