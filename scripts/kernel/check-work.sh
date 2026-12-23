#!/usr/bin/env bash
# Run after check-link.sh. Check the row graph against the linked supervisor,
# then check a Form proof for every advertised numeric or affine summary.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 && -s $1 && -s $2 ]]
root=$(cd "$(dirname "$0")/../.." && pwd)
d=$(mktemp -d "${TMPDIR:-/tmp}/form-work.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
inputs() {
  sha256sum -- "$1" "$2" "$root/form" "$root/FormLang/SystemWork.form" "$root/scripts/kernel/Work.awk"
}
seal=$(inputs "$@")
cp "$root/FormLang/SystemWork.form" "$d/"
{
  nm -g --defined-only -- "$1"
  echo DISASSEMBLY
  objdump -m i386:x86-64 -d -z -j .text --no-show-raw-insn -- "$1"
} | awk -f "$root/scripts/kernel/Work.awk" "$2" - > "$d/WorkProof.form"
"$root/form" --check "$d/WorkProof.form" > "$d/check" || { tail -5 "$d/check" >&2; exit 1; }
# Do not accept an incomplete quotation, even when the fragment checks.
awk '$1=="work" {
       if ($3!="instructions=symbolic") print "kernelBill_" $2
       if ($5!="stack_bytes=symbolic") print "kernelStack_" $2
     }' "$2" | sort > "$d/expected"
awk '$1=="checked" && $2 ~ /^kernel(Bill|Stack)_/ && $3=="by" && $4=="term" {print $2}'     "$d/check" | sort > "$d/checked"
cmp "$d/expected" "$d/checked"
[[ $(inputs "$@") == "$seal" ]]
awk '$1=="work" {n++; b+=($3!="instructions=symbolic"); s+=($5!="stack_bytes=symbolic")}
     $1=="raw" {r++}
     END {printf "Form: %d linked procedures, %d instruction and %d stack proofs, %d raw unpriced\n",n,b,s,r}' "$2"
