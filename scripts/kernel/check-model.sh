#!/usr/bin/env bash
# Native closure gate for all three checked system links. The calling
# publisher pins this file; this file pins every proof input and adapter.
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
inputs() (
  cd "$root"
  sha256sum -- FormLang/{BinNat,BinNatLeaf,EffectTape,EffectTapeLaws,Equality,ImageFold,IsaCost,MachineEvent,MachineEventLaws,NatDivMod,NatLin,NatMinMax,Native,Program,ProgramBase,ProgramCharge,ProgramChargeLaws,ProgramChargeScalar,ProgramChargeVector,ProgramImage,ProgramPrefix,ProgramPrefixLaws,ProgramResult,ProgramScalar,ProgramTraffic,ProgramTrafficLaws,ProgramVector,ProgramWalk,ProgramWalkLaws,SystemAccess,SystemAccessLaws,SystemPrefix,SystemPrefixLaws,SystemSpace,SystemSpaceLaws,SystemWork,TsoBase,TsoLogic,X64Isa}.form \
    scripts/kernel/{Work.awk,RawWork.awk,Effects.awk,check-work.sh,check-raw-work.sh,check-effects.sh} | sha256sum
)
verify() {
  local work
  work=$(inputs)
  [[ ${work%% *} == 6c5b8422963b0a06f653d243c0e6d487f26748a9d1d201b7d1642b9a8c5eabc1 ]] || { echo 'Form: missing or changed work evidence' >&2; exit 1; }
}
verify
if [[ $# == 1 && $1 == --preflight ]]; then
  for name in ProgramPrefixLaws ProgramTrafficLaws MachineEventLaws EffectTapeLaws SystemPrefixLaws SystemAccessLaws SystemSpaceLaws; do
    "$root/form" --check "$root/FormLang/$name.form"
  done | awk '$1=="checked" && $3=="by" && $4=="term" {got[$2]=1}
     END {split("pxExact pxReadsBill pxWritesBill meImageBytes etSteps etReads etWrites spProjection saComposition saConservation spaceConservation",req)
          for (i in req) if (!got[req[i]]) {print "missing model proof " req[i] > "/dev/stderr"; exit 1}}'
else
  [[ $# == 2 && -s $1 && -s $2 ]]
  seal=$(sha256sum -- "$root/form" "$1" "$2")
  bash "$src/check-raw-work.sh" "$1" "$2"
  bash "$src/check-work.sh" "$1" "$2"
  bash "$src/check-effects.sh" "$2"
  [[ $(sha256sum -- "$root/form" "$1" "$2") == "$seal" ]]
fi
verify
