#!/usr/bin/env bash
# From the project root, build all Form candidates against private Lean
# references (Python 3, pinned ./form and GNU binutils), then exercise the
# published objects and the two intentionally broken user-copy tables.
set -euo pipefail
export LC_ALL=C
O=${1:-${TMPDIR:-/tmp}/formlang-x64}
src=$(dirname "$0")/x64
sha256sum --check --status bootstrap/form.sha256
python3 -B "$src/test_user_copy.py"
lake exe x64obj "$O"

# Require exactly the relative user-load and landing fields when present.
# readelf prints the addends in hexadecimal. No leaf has code relocations.
check_elf() {
  local name=$1 expected='' actual
  readelf -h "$O/$name.o" | grep -F 'REL (Relocatable file)' >/dev/null
  objdump -d "$O/$name.o" > "$O/$name.dis"
  if grep -Fq '(bad)' "$O/$name.dis"; then
    echo "$name: invalid instruction" >&2
    exit 1
  fi
  if [[ $# == 2 ]]; then
    expected="'.rela__ex_table'
0000000000000000 R_X86_64_PC32 .text + 1d
0000000000000004 R_X86_64_PC32 .text + $2"
  fi
  actual=$(readelf -Wr "$O/$name.o" | awk '
    /^Relocation section/ {print $3}
    $3 ~ /^R_/ {print $1, $3, $5, $6, $7}')
  if [[ $actual != "$expected" ]]; then
    echo "$name: unexpected relocations: $actual" >&2
    exit 1
  fi
}
check_elf form_bulk_copy
check_elf form_frame_zero
check_elf form_desc_write
check_elf form_copy_from_user 33
check_elf form_copy_from_user_mut_notable
check_elf form_copy_from_user_mut_land 36

run_harness() {
  cc -O2 -Wall -o "$O/$1" "$src/$1.c" "$O/$2.o"
  "$O/$1"
}
run_harness harness form_bulk_copy
run_harness harness_zero form_frame_zero
run_harness harness_desc form_desc_write
run_harness harness_uc form_copy_from_user

# No table must fault without recovery. Landing on ret must return a wrong count.
for m in notable land; do
  cc -O2 -Wall -o "$O/harness_uc_$m" "$src/harness_uc.c" "$O/form_copy_from_user_mut_$m.o"
  rc=0; "$O/harness_uc_$m" >/dev/null 2>&1 || rc=$?
  if [[ $m == notable ]]; then want=3; else want=1; fi
  [[ $rc == "$want" ]] || { echo "mutant $m: exit $rc, expected $want" >&2; exit 1; }
  echo "mutant $m killed (exit $rc)"
done

# Validate the linked text and fixup spans, not just relocatable objects.
lake build FormLang.Backend.X64UserCopySafety
python3 -B "$src/check_user_link.py" "$O"
