#!/usr/bin/env bash
# Trusted host tools, not verified Form programs. Invoke after check_bytes linux.
# Pin SHA256(whole ELF || annotated GNU objdump stream), including raw stubs.
# Updates require manual review. Syscall effects beyond entry, faults, signal
# delivery, return targets and environmental state are external assumptions.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../.." && pwd)
src=$root/scripts/kernel
q=$src/machine
awkfile=$src/LinuxEvents.awk
# The caller may request the reviewed launcher map in its private build.
launcher=
if [[ $1 == --launcher ]]; then launcher=$2; shift 2; [[ ! -e $launcher && ! -L $launcher ]]; fi
d=$(mktemp -d "${TMPDIR:-/tmp}/linux-events.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
(( $# && $# % 2 == 0 ))
declare -A pin seen
while read -r names digest; do pin[$names]=$digest; done <<'PINS'
AccountProbe 25d65b84a423e05409a1e7f6754ed4ff43a8b523b23c780e4519ef000d7fbb11
AlarmProbe b49fd95855d8b650b0a752c6fd5bf9188c15fdbacd497d7626383ee8bdc0c953
Bench ba860f97f4a2cabbb328749be734aff94cfc2abc035b6b0af9550cb430f3ca59
Build bbb637e586b8e213b0bf298cb090a82f11b3e28e600d62ae595110df04944336
BuildBench b0d9017b062daf890159f3f686ebe5e5d48ee45fd5ee7ddd4241fd7a6161be38
ByteLockProbe 6a03328f9ddd78a9b99336ec4f8cc0a7fc6943edb206450a356ef81bb9fba870
ClockProbe b903cd6f592afa215863cdbd8304f9c30f813b1a222dcd64e5c426c306eabb07
CloseProbe 6e77b91a77b05125a13600673f19cf19b614cdf54e8e6b49fae8ee5057679ebe
CpuTimerProbe 3b8488361be4a75e48700fa9d12a21501a4876cafbd2bd0035f34f0298f4ea77
DemandProbe 2c792dfd58440a7563303b704fda882f56d6382872caa41a6ce488a7d02935ab
EofProbe 7d08ec860b0cdbc040d985bd984c53901b1947d503ed32286eddadfae3425a0a
FaultProbe 82418e84541cd25eb802a5a7af91d29ae06f78906183836a9f3290d0c774f1d5
Run,Bind,Tree,Watch,Monitor,Rtc,Console,Burst,Stream,Relay,Vcpu,Seal,Pack c7a0fb85baa5e26d09fda07353527deefa0171133be650b072bdedd2a7a0d758
GuardProbe 912f350e4d57ef5cb50484dd94af5aad82e678b931d41b5a554ae94d332cdce1
LeafProbe 726e1c414a54d145cd1d9096f7d475bfcb559f99578fa33fa5370e3cf683d3c8
LoopProbe 0e00d5d08af1e95d7f3ad15a24c2812b90bd9ae63733b0f64a508423615c78e8
MoveProbe 8fd3df9edc6dc3f601a9fcc13a9bc2a81bb9089277dffe0e28709013dd986462
Pack 5ee63e7d4eba25743eb8a994fb06af9933fee39ac94f2be040ad3f74f402bfd9
PacketProbe 03099a7cc87d5d264ee7f0f99e83a65334f5c31d62e07614876e7872faca1326
PolicyProbe 512157bbdafbca511bcb41d7cfb676cfbf5647ae6167bd3d3ae2d7850bb8e877
PrivateProbe 3e41bdcbfca4a458d8c781e551e011155332b4f6300c2e57d6493aff0f97d560
Probe e866f935a11146c20339f3b716b2c4b3c71c8498b516785241c2a66064afa0ac
ReserveProbe bd231844bdb63992e23adab0a950d55fd770609cb34180611a837a2640378a97
ReturnProbe e355ab531494e712dddf1fb27f2f15128ce3be2ab417c5201389fd8bc3e21ff7
RollbackProbe f8313d6ec430e490a3758876f9a7508237b35452c7094b613f5d6e41ddfcaaa6
RouteProbe 7b353cc31ee5eee53ef3568571d8ca498ee1c6b9e1ab467f7be94afd498c7694
RunProbe 4c8a74a573b62a29377311d56943528e5449a4bbab961ac7b32031ba2f066a65
Seal 03bd2da5e428f9bb4dacd4030db1bcbd1875e5228ce2feab1e79c076f8b495e7
SessionProbe 99cb11f35674d5a7238eecf56771f580f7c912e2e87c6ceccdb1e92a85156018
SignalProbe 8f8a98f513f458865a8e840564d8a772090414b512c471d3950bb7eb896caf08
StorageProbe 6af92fa69710ed855d567b87c8540256486ae1739f271e9e69fcd7a3a4962bf3
StreamProbe 31e0e91a0e544b8e67fec885a4c59f7e4ebf48f6bd4c2b0854f26b7855080204
SweepProbe 54f4082078e1a8b968d2981f625260bf8e6e505d46f0d440665cd9ddb4a72dd1
Threads ddb1a4a386e20236b3458d0dff27d2ac49b2864edd07bce2c565b73d94857b3b
ToolService 966cd818665214474e38aadb03929096041766bc151ca8e10b1081df048fde8a
WordProbe afaa8741d13a93d59c62fa99ac5cef8fffb58d256b8bc147368429eff8e64cb6
PINS
files=()
while (( $# )); do
    elf=$1 names=$2; shift 2
    [[ $names =~ ^[A-Za-z][A-Za-z0-9,]*$ && -f $elf ]]
    [[ -n ${pin[$names]-} && ! ${seen[$names]-} ]] || exit 1
    seen[$names]=1
    files+=("$elf")
    sha256sum -- "$elf" >>"$d/seal"
    objdump -fhdwz -M att -- "$elf" | awk -v name="$names" -f "$awkfile" >"$d/trace"
    hash=$(cat -- "$elf" "$d/trace" | sha256sum)
    [[ ${hash%% *} == "${pin[$names]}" ]] || { echo "LinuxEvents: stale ELF or effects: $names" >&2; exit 1; }
    # Reuse the production proof quotation for the row/procedure partition.
    # The raw gaps are the fixed trusted Linux assembly, never ordinary rows.
    w=$d/${#seen[@]}
    mkdir "$w"
    od -An -v -tx1 -- "$elf" > "$w/bytes"
    nm -n -- "$elf" > "$w/symbols"
    awk -v dump="$w/bytes" -v names="$w/symbols" -v dir="$src" \
        -v roots="${names//,/ }" -v artifact="$elf" -v intervals="$w/rows" \
        -f "$q/QuoteNumbers.awk" -f "$q/QuoteSource.awk" -f "$q/QuoteElf.awk" \
        -f "$q/QuoteGlobals.awk" -f "$q/QuoteRows.awk" -f "$q/QuoteImage.awk" \
        -f "$src/LinuxRows.awk" > /dev/null
    awk -v boundary="$w/raw" -v ordinary="$w/ordinary" \
        -f "$src/Templates.awk" -f "$src/LinuxSites.awk" "$w/rows" "$d/trace"
    bash "$src/check-image.sh" "$elf" "$d/trace" "$w" "$names"
    if [[ $names == Run,* ]]; then snapshot=$w/image; fi
    cat "$d/trace" >>"$d/all"
    echo end >>"$d/all"
done
cp "$root"/FormLang/{Native,Equality,TsoLogic,TsoBase,BinNatLeaf,MachineEvent,EffectTape}.form "$d/"
awk -v quote=1 -v manifest="$d/need" -f "$awkfile" "$d/all" >"$d/LinuxTraffic.form"
"$root/form" --check "$d/LinuxTraffic.form" >"$d/log" || { tail "$d/log" >&2; exit 1; }
awk 'NR==FNR {need[$1]=$2; n+=$2*length(substr($1,9)); next}
     $1=="checked" && $2~/^traffic_/ && $3=="by" && $4=="term" {
         if(!($2 in need)) exit 1
         delete need[$2]; proofs++
     }
     END {if(!proofs || length(need) || n!=total) exit 1
          print "Linux host tools: " n " instructions, " proofs " Form effect proofs"}' \
    total="$(awk 'length($1)==1 {n++} END{print n}' "$d/all")" "$d/need" "$d/log"
sha256sum -- "${files[@]}" | cmp - "$d/seal"
if [[ -n $launcher ]]; then
    [[ -s $snapshot ]]
    ( set -C; cat "$snapshot" > "$launcher" )
fi
