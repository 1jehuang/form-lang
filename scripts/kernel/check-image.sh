#!/usr/bin/env bash
# Internal final pass of check-model.sh. $3 is the publisher's fresh private
# directory containing raw and ordinary plans; never accept a caller's map.
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
d=$3
objcopy -O binary --only-section=.text -- "$1" "$d/text"
objdump -h -- "$1" | awk '$2==".text" {print $4,$3; n++} END {exit n!=1}' > "$d/location"
objdump -f -- "$1" | awk '$1=="start" && $2=="address" {print substr($3,3); n++} END {exit n!=1}' > "$d/entry"
read -r base size < "$d/location"
read -r entry < "$d/entry"
# The sole aligned Linux probe carries a trailing zero-filled data object
# in .text. Its ELF digest, padding bytes, instruction boundaries and all
# control targets are checked by check-linux-events before this step.
if [[ ${4-} == PrivateProbe ]]; then
  [[ $base == 0000000000404000 && $size == 00004001 && $entry == "$base" ]]
  size=00000e42
  truncate -s "$((16#$size))" "$d/text"
fi
elf=$(sha256sum < "$1")
report=$(sha256sum < "$2")
{
  echo TEXT "$base" "$size" "$entry" "${elf%% *}" "${report%% *}"
  cat "$d/raw" "$d/ordinary"
  echo BYTES
  od -An -v -tx1 "$d/text"
} | awk -v layout="${4-}" -f "$src/Model.awk" > "$d/image"
# This second decoder consumes only bytes, not objdump mnemonics or
# printed operands. In particular it checks relative target ordinals.
awk -f "$src/Operands.awk" "$d/image"
skip=0
if [[ $entry == 0010000c && $base == 00100000 ]]; then skip=12; fi
mkdir "$d/source"
cp "$root"/FormLang/{BinNat,BinNatLeaf,Equality,MachineEvent,NatArith,NatArithLeaf,NatDivMod,NatInt,NatIntLeaf,NatLin,NatMinMax,Native,PList,PListLeaf,SystemAccess,SystemAccessLaws,SystemAccount,SystemBits,SystemDependency,SystemDependencyLaws,SystemEncoding,SystemExec,SystemImage,SystemImageLaws,SystemInstruction,SystemLink,SystemModel,SystemModelLaws,SystemPrefix,SystemPrefixLaws,SystemProgress,SystemProgressLaws,SystemRam,SystemRegisters,SystemRelative,SystemSettlement,SystemSettlementLaws,SystemSpace,SystemSpaceLaws,SystemText,SystemUse,SystemWord,TsoBase,TsoLogic,X64Isa}.form "$d/source/"
cd "$d/source"
od -An -v -tx1 ../text | awk -v skip="$skip" -f "$src/QuoteModel.awk" ../image -
# No page is a free-standing closed program. Each is a concrete term with
# independently quoted bytes and a theorem for *any* surrounding image.
# Use bounded independent jobs. Check receipts in original address order.
mapfile -t files < pages
(( ${#files[@]} && ${#files[@]} < 1024 ))
work() {
  local i file
  for ((i=$1; i<${#files[@]}; i+=3)); do
    file=${files[i]}
    "$root/form" --check "$file" >"../$file.log" || { tail -3 "../$file.log" >&2; return 1; }
  done
}
pids=()
for j in 0 1 2; do work "$j" & pids+=("$!"); done
bad=0
for pid in "${pids[@]}"; do wait "$pid" || bad=1; done
(( !bad )) || exit 1
for file in "${files[@]}"; do cat "../$file.log"; done |
  awk '$1=="checked" && $2~/^im(Bytes|Link|Run|Account)[0-9]+$/ && $3=="by" && $4=="term" {print $2}' > ../checked
cmp expected ../checked
awk 'NR==2 {print "Form: linked image,",$5,"sites,",$3,"bytes, entry ordinal",$4}' ../image
