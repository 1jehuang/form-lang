#!/usr/bin/env bash
# Run after Seal and the independent link check. Never execute the guest.
set -euo pipefail
export LC_ALL=C
[[ $# == 1 && -f $1 && -s $1 ]] || { echo 'usage: check.sh IMAGE' >&2; exit 2; }
image=$(realpath -e -- "$1")
cd "$(dirname "$0")/../.."
root=$PWD
manifest=scripts/kprint/inputs.sha256
inputs() {
  sha256sum -- "$image" form bootstrap/form.sha256 "$manifest"
}
seal=$(inputs)
host=$(sha256sum -- form)
if ! cmp -s bootstrap/form.sha256 <(printf '%s\n' "$host") &&
   ! cmp -s bootstrap/form.sha256 <(printf '%s\n' "${host%% *}"); then
  echo 'print: mismatched Form host' >&2; exit 1
fi
sha256sum --strict --check --status "$manifest"
# Resolve only reviewed siblings in a fresh directory. No stale generated
# module or unlisted import in the checkout can satisfy this invocation.
d=$(mktemp -d "${TMPDIR:-/tmp}/form-print.XXXXXXXX")
d=$(realpath -- "$d")
trap 'rm -rf -- "$d"' EXIT
while read -r digest path; do
  [[ $digest =~ ^[0-9a-f]{64}$ && $path =~ ^(FormLang|scripts/kprint)/[a-zA-Z0-9_]+\.(form|txt|awk|sh)$ ]]
  cp --parents -- "$path" "$d/"
done < "$manifest"
cp -- form "$d/"
(
  cd "$d"
  [[ $(sha256sum -- form) == "$host" ]]
  sha256sum --strict --check --status "$root/$manifest"
  cp scripts/kprint/{KPrintImage,Resident}.form FormLang/
  quote() {
    od -An -v -tu1 -- "$image" | awk -f scripts/kprint/quote.awk scripts/kprint/sites.txt -
  }
  quote > FormLang/KPrintInput.form
  PATH='' ./form --check FormLang/Resident.form > receipt
  # Each decision and both public conclusions must have checked by term,
  # with no axiom annotations. An empty or truncated receipt is not proof.
  awk 'NF!=4 || $1!="checked" || $3!="by" || $4!="term" {bad=1}
       {seen[$2]++}
       $2 ~ /^kSite[0-9]+$/ {sites++}
       END {
         n=split("k_size kv_totals k_admission k_body0 k_body1 k_body2 k_body3 k_body4 k_checkN k_check k_trace",names)
         for (i=1;i<=n;i++) if (seen[names[i]]!=1) bad=1
         exit bad || sites!=10
       }' receipt || { echo 'print: incomplete or axiomatic evidence' >&2; exit 1; }
  quote | cmp - FormLang/KPrintInput.form
  cmp scripts/kprint/KPrintImage.form FormLang/KPrintImage.form
  cmp scripts/kprint/Resident.form FormLang/Resident.form
  sha256sum --strict --check --status "$root/$manifest"
  [[ $(sha256sum -- form) == "$host" ]]
)
sha256sum --strict --check --status "$manifest"
[[ $(inputs) == "$seal" ]] || { echo 'print: evidence or image changed' >&2; exit 1; }
echo 'Form: linked print traces, 6 calls, 10 origins, 709 PCs, 1241 states, 24 printing states'
