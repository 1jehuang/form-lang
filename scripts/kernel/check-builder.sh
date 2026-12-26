#!/usr/bin/env bash
# Close the two raw BuildHost procedures against their actual text. Run
# after machine/check.sh and alongside the independent Linux ledger gate.
# Binutils/od are extraction adapters, not trusted for instruction semantics.
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
form=$src/../../form
[[ $# == 1 && -f $1 && ! -L $1 ]]
d=$(mktemp -d "${TMPDIR:-/tmp}/form-builder.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
cp -- "$src"/{Words,BuildABI,BuildEncoding}.form "$d/"
objdump -fh -- "$1" >"$d/map"
nm -n -- "$1" >>"$d/map"
od -An -v -tx1 -- "$1" >"$d/bytes"
awk '
function hex(h,  n,i) {
    sub(/^0x/, "", h); sub(/^0+/, "", h)
    if (h !~ /^[0-9a-f]+$/ || length(h) > 7) exit 1
    for (i=1; i<=length(h); i++) n=16*n+index("0123456789abcdef",substr(h,i,1))-1
    return n
}
function tape(a,b,  i) {
    for (i=a; i<b; i++) printf "(beByte 0x%s ",byte[i]
    printf "beNil"; for (i=a; i<b; i++) printf ")"
}
NR==FNR {
    if ($1=="start" && $2=="address") { entry=hex($3); e++ }
    if ($2==".text") { size=hex($3); base=hex($4); off=hex($6); t++ }
    if ($2=="T") { sym[$3]=hex($1); seen[$3]++ }
    next
}
{
    for (i=1; i<=NF; i++) {
        if ($i !~ /^[0-9a-f][0-9a-f]$/) exit 1
        if (n>=off && n<off+38) byte[base+n-off]=$i
        n++
    }
}
END {
    start=sym["_start"]; raw=sym["fk_5_raw"]; run=sym["fk_1_run"]; target=sym["fk_1_build"]
    if (e!=1 || t!=1 || seen["_start"]!=1 || seen["fk_5_raw"]!=1 || seen["fk_1_run"]!=1 ||
        seen["fk_1_build"]!=1 || start!=entry || start!=base || raw-start!=20 || run-raw!=18 ||
        target<run || target>=base+size || n<off+size) exit 1
    print "import BuildEncoding"
    printf "theorem BEActual : BEImage "; tape(start,raw); printf " "; tape(raw,run)
    printf " 0x%x 0x%x 0x%x := BEChecked\n",entry,raw,target
}' "$d/map" "$d/bytes" >"$d/BuildWitness.form"
"$form" --check "$d/BuildWitness.form" >"$d/proof"
grep -Fxq 'checked BEActual by term' "$d/proof"
echo 'Form: checked linked builder entry and syscall ABI (38 bytes)'
