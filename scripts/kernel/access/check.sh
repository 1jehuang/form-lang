#!/usr/bin/env bash
# Private successor of check-model.sh, never an independent admission path.
# The publisher supplies its newly checked supervisor (ELF, work, model)
# and the exact source directory exported by that same invocation.
set -euo pipefail
export LC_ALL=C
[[ $# == 4 && -d $4 ]]
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/.." && pwd)
root=$(cd "$src/../.." && pwd)
elf=$(realpath -e -- "$1")
work=$(realpath -e -- "$2")
model=$(realpath -e -- "$3")
quote=$(realpath -e -- "$4")
image=$(sha256sum < "$elf")
report=$(sha256sum < "$work")
# Exclude the Multiboot header, not an arbitrary prefix selected by a model.
awk -v image="${image%% *}" -v report="${report%% *}" '
  NR==1 {ok=($0=="form-model 1 " image " " report)}
  NR==2 {ok=ok && $0~/^text 10000c [1-9][0-9]* 0 [1-9][0-9]*$/; exit}
  END {exit !(NR==2 && ok)}' "$model" || {
    echo 'Form: wrong supervisor or origin for access proof' >&2; exit 1;
}
d=$(mktemp -d "${TMPDIR:-/tmp}/form-access.XXXXXXXX")
d=$(cd "$d" && pwd)
trap 'rm -rf -- "$d"' EXIT
cd "$d"
# Reconstruct the cut from the linked image. Compare every page, port and
# dimension with what Form just checked, not just the list of unit names.
objcopy -O binary --only-section=.text -- "$elf" text
od -An -v -tx1 text | awk -v skip=12 -v recipes="$root/bootstrap/host.txt" \
    -v ledger="$work" -v probe=0 -f "$src/Recipes.awk" -f "$src/QuoteModel.awk" "$model" -
awk -f "$src/Coverage.awk" pages "$model" > expected
sha256sum -- pages units expected Bound*.form > inventory
(cd "$quote" && sha256sum --check --strict --status "$d/inventory") || {
    echo 'Form: access evidence differs from checked supervisor' >&2; exit 1;
}
# Use only reviewed sources. In particular, never import a proof from the
# caller's working directory or a second copy of the page policy.
for f in "$quote"/*.form; do
    file=${f##*/}
    [[ $file == Bound* ]] && continue
    cmp -- "$f" "$root/FormLang/$file"
    cp -- "$root/FormLang/$file" .
done
(cd "$root" && sha256sum --check --strict --status "$here/inputs.sha256")
while read -r hash path extra; do
    [[ $path =~ ^(FormLang|scripts/kernel)/[A-Za-z][A-Za-z0-9_]*[.]form$ && -z $extra ]]
    [[ ! -e ${path##*/} && ! -L $root/$path ]]
    cp -- "$root/$path" .
done < "$here/inputs.sha256"
cp -- "$here"/*.form .
awk -f "$here/Install.awk" units > AccessImage.form
# Split at XGrants to bound the size of each checker input. Both roots
# close the contract over the same executable userOk in this directory.
require_terms() {
    local root_file=$1
    shift
    "$root/form" --check "$root_file" > checked || { tail -4 checked >&2; exit 1; }
    awk -v names="$*" '
      $1=="checked" && $3=="by" && $4=="term" {got[$2]++}
      END {
        split(names, req)
        for (i in req) if (got[req[i]]!=1) {print "missing access proof " req[i] > "/dev/stderr"; exit 1}
      }' checked
}
require_terms AccessClients.form xGrant xGrants xcSlice xrTake xtCheck xtLoad xtSafe xuSafe xConsume xClients
require_terms AccessImage.form imWhole0 ahShape alFloor alTop amMask axExact ayMask azFirstPass azSecondReject \
    auSweep abBad abEmpty abSound abComplete adSpan xGrant xGrants atTape adLive ajLive awSlotExact akEffects \
    afExact afSuccess aqDenied afaultExact afaultRetry agFetch agExact akRead akWrite auReflect aeRound \
    brExact brRead bdTail bpRest bfLast bfByte bfFrame bfReadback bqEntry bmSlot bmGrant bmExact bmRetry \
    auWrites anExact ajRetry fitAddress fitEnd agStock admittedAccess
printf 'Form: supervisor access proof, %d units at 0x10000c\n' "$(( $(wc -l < units) - 1 ))"
