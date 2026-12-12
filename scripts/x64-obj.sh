#!/usr/bin/env bash
# Emit form_bulk_copy.o, form_frame_zero.o form_desc_write.o and form_copy_from_user.o from the verified x86-64 backend, check the ELF with
# readelf/objdump, link it into a C harness and run the differential test.
set -euo pipefail
O=${1:-${TMPDIR:-/tmp}/formlang-x64}
lake build x64obj >/dev/null
lake exe x64obj "$O"
readelf -h "$O/form_bulk_copy.o" | grep -q 'REL (Relocatable file)'
objdump -d "$O/form_bulk_copy.o" > "$O/form_bulk_copy.dis"
! grep -q '(bad)' "$O/form_bulk_copy.dis"
cc -O2 -Wall -o "$O/harness" "$(dirname "$0")/x64/harness.c" "$O/form_bulk_copy.o"
"$O/harness"
readelf -h "$O/form_frame_zero.o" | grep -q 'REL (Relocatable file)'
objdump -d "$O/form_frame_zero.o" > "$O/form_frame_zero.dis"
! grep -q '(bad)' "$O/form_frame_zero.dis"
cc -O2 -Wall -o "$O/harness_zero" "$(dirname "$0")/x64/harness_zero.c" "$O/form_frame_zero.o"
"$O/harness_zero"
readelf -h "$O/form_desc_write.o" | grep -q 'REL (Relocatable file)'
objdump -d "$O/form_desc_write.o" > "$O/form_desc_write.dis"
! grep -q '(bad)' "$O/form_desc_write.dis"
cc -O2 -Wall -o "$O/harness_desc" "$(dirname "$0")/x64/harness_desc.c" "$O/form_desc_write.o"
"$O/harness_desc"
# G6: copy_from_user leaf with an __ex_table fixup entry (two R_X86_64_PC32 relocations).
U="$O/form_copy_from_user.o"
readelf -h "$U" | grep -q 'REL (Relocatable file)'
readelf -r "$U" | grep -c 'R_X86_64_PC32 .* \.text + ' | grep -qx 2
objdump -d "$U" > "$O/form_copy_from_user.dis"
! grep -q '(bad)' "$O/form_copy_from_user.dis"
cc -O2 -Wall -o "$O/harness_uc" "$(dirname "$0")/x64/harness_uc.c" "$U"
"$O/harness_uc"
# Mutants must be rejected: no table (unhandled fault, exit 3), landing on ret (wrong count).
for m in notable land; do
  cc -O2 -Wall -o "$O/harness_uc_$m" "$(dirname "$0")/x64/harness_uc.c" "$O/form_copy_from_user_mut_$m.o"
  rc=0; "$O/harness_uc_$m" >/dev/null 2>&1 || rc=$?
  want=$([ $m = notable ] && echo 3 || echo 1)
  [ $rc = "$want" ] || { echo "mutant $m: exit $rc, expected $want"; exit 1; }
  echo "mutant $m killed (exit $rc)"
done
