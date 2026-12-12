#!/usr/bin/env bash
# Emit form_bulk_copy.o and form_frame_zero.o from the verified x86-64 backend, check the ELF with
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
