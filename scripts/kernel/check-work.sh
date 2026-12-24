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
(
# The proof graph shares earlier lemmas. Do not split a theorem RHS or
# repeat dependencies: import each preceding chunk and check one root.
cd "$d"
awk 'BEGIN {name="WorkPart0"}
     /^[a-z]/ && used>110000 {older=name; name="WorkPart" ++i; used=0; print "import " older > (name ".form")}
     {used+=length+1; print > (name ".form")}
     END {if (!used) exit 1; print name ".form"}' WorkProof.form > root
"$root/form" --check "$(cat root)"
) > "$d/check" || { tail -5 "$d/check" >&2; exit 1; }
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
