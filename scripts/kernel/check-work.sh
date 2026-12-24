#!/usr/bin/env bash
# Run after check-link.sh. Check the row graph against the linked supervisor,
# then check a Form proof for every advertised numeric or affine summary.
set -euo pipefail
export LC_ALL=C
[[ ( $# == 2 || ( $# == 3 && $3 == --sites ) ) && -s $1 && -s $2 ]]
# Descriptor 3 is an internal, private plan for check-model. A nonzero
# status invalidates the entire plan; no user-visible partial map.
plan=
if [[ ${3-} == --sites ]]; then plan=/dev/fd/3; fi
root=$(cd "$(dirname "$0")/../.." && pwd)
d=$(mktemp -d "${TMPDIR:-/tmp}/form-work.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
inputs() {
  sha256sum -- "$1" "$2" "$root/form" "$root/FormLang/SystemWork.form" "$root/scripts/kernel/Templates.awk" "$root/scripts/kernel/Work.awk"
}
seal=$(inputs "$@")
cp "$root/FormLang/SystemWork.form" "$d/"
{
  nm -g --defined-only -- "$1"
  echo DISASSEMBLY
  objdump -m i386:x86-64 -d -z -j .text --no-show-raw-insn -- "$1"
} | awk -v plan="$plan" -f "$root/scripts/kernel/Templates.awk" -f "$root/scripts/kernel/Work.awk" "$2" - > "$d/WorkProof.form"
# Independent graphs, each with its own chain of declaration chunks.
cd "$d"
awk '/^import SystemWork$/ {batch++; used=0; name="WorkPart" ++i}
     /^[a-z]/ && used>110000 {older=name; name="WorkPart" ++i; used=0; print "import " older > (name ".form")}
     {used+=length+1; print > (name ".form"); roots[batch]=name}
     END {if (!batch) exit 1; for (j=1;j<=batch;j++) print roots[j] ".form"}' WorkProof.form > root
while IFS= read -r proof; do
  "$root/form" --check "$proof" >> check || { tail -5 check >&2; exit 1; }
done < root
cd - >/dev/null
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
     END {printf "Form: %d linked procedures, %d instruction and %d stack proofs, %d machine entries\n",n,b,s,r}' "$2"
