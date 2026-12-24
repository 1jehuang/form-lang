#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
[[ $# == 1 && -s $1 ]]
root=$(cd "$(dirname "$0")/../.." && pwd)
d=$(mktemp -d "${TMPDIR:-/tmp}/form-effects.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lib=("$root"/FormLang/{Native,Equality,TsoLogic,TsoBase,BinNatLeaf,MachineEvent,SystemInstruction,EffectTape}.form)
inputs() { sha256sum -- "$1" "$root/form" "$root/scripts/kernel/Effects.awk" "${lib[@]}"; }
seal=$(inputs "$1")
cp "${lib[@]}" "$d/"
awk -v manifest="$d/expected" -v counts="$d/counts" -f "$root/scripts/kernel/Effects.awk" < "$1" > "$d/Traffic.form"
"$root/form" --check "$d/Traffic.form" > "$d/check" || { tail -5 "$d/check" >&2; exit 1; }
read -r rows raw reps < "$d/counts"
total=$(awk '$0=="local instructions per visit:" {exit}
             $1=="row" {sum+=substr($3,14)} END {print sum+0}' < "$1")
awk -v total="$total" -v raw="$raw" -v reps="$reps" '
     NR==FNR {
       need[$1]=$2; n++; uses+=$2
       if ($1~/^bridge_/) { copies[$1]=$2; paired+=$2; next }
       tags=substr($1,9)
       if (tags!="empty") instructions+=length(tags)*$2
       if (tags~/^[MBQRO]$/) symbolic+=$2
       next
     }
     $1=="checked" && $2~/^(traffic|bridge)_/ && $3=="by" && $4=="term" {
       if (!($2 in need)) exit 1
       used+=need[$2]; delete need[$2]
     }
     FILENAME==ARGV[3] && $0=="local instructions per visit:" {exit}
     FILENAME==ARGV[3] && $1=="row" {
       ops=substr($(NF-1),5); tags=substr($NF,9)
       key="bridge_" (ops=="-" ? "empty" : ops) "_" (tags=="-" ? "empty" : tags)
       if (--copies[key]<0) exit 1
       rows++
     }
     END {if (paired!=rows || !n || length(need) || used!=uses || symbolic+0!=reps || instructions+0!=total+raw) exit 1}' "$d/expected" "$d/check" "$1"
[[ $(inputs "$1") == "$seal" ]]
echo "Form: $(wc -l < "$d/expected") effect proofs covering $rows rows, $raw raw instructions ($reps symbolic REP sites)"
