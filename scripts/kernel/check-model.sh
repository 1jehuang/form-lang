#!/usr/bin/env bash
# Native closure gate for every checked system link. The calling
# publisher pins this file; this file pins every proof input and adapter.
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
inputs() (
  cd "$root"
  sha256sum -- FormLang/{BinNat,BinNatLeaf,EffectTape,EffectTapeLaws,Equality,ImageFold,IsaCost,IsaResource,MachineEvent,MachineEventLaws,NatDivMod,NatLin,NatMinMax,Native,PList,PListLeaf,Program,ProgramBase,ProgramBound,ProgramCharge,ProgramChargeLaws,ProgramChargeScalar,ProgramChargeVector,ProgramImage,ProgramPrefix,ProgramPrefixBounds,ProgramPrefixContracts,ProgramPrefixLaws,ProgramResult,ProgramScalar,ProgramTotal,ProgramTraffic,ProgramTrafficLaws,ProgramVector,ProgramWalk,ProgramWalkLaws,SystemAccess,SystemAccessLaws,SystemBits,SystemBitsLaws,SystemExample,SystemExec,SystemExecFrame,SystemInstruction,SystemModel,SystemModelLaws,SystemPrefix,SystemPrefixLaws,SystemProgress,SystemProgressLaws,SystemRam,SystemRamLaws,SystemRegisters,SystemRegistersLaws,SystemSpace,SystemSpaceLaws,SystemWord,SystemWordLaws,SystemWork,TsoBase,TsoLogic,X64Isa}.form \
    scripts/kernel/{Work.awk,RawWork.awk,Effects.awk,check-work.sh,check-raw-work.sh,check-effects.sh,LinuxEvents.awk,check-linux-events.sh} | sha256sum
)
verify() {
  local work
  work=$(inputs)
  [[ ${work%% *} == 1cd28531d366070c48085844c2110838f5545324277acb939c5117485357e1ee ]] || { echo 'Form: missing or changed work evidence' >&2; exit 1; }
}
verify
if [[ $# == 1 && $1 == --preflight ]]; then
  for name in ProgramPrefixBounds ProgramTrafficLaws MachineEventLaws EffectTapeLaws SystemAccessLaws SystemSpaceLaws SystemModelLaws SystemProgressLaws SystemRegistersLaws SystemRamLaws SystemWordLaws SystemBitsLaws SystemExecFrame SystemExample; do
    "$root/form" --check "$root/FormLang/$name.form"
  done | awk '$1=="checked" && $3=="by" && $4=="term" {got[$2]=1}
     END {split("pxExact pxReadsBill pxWritesBill meImageBytes etSteps etReads etWrites spProjection saComposition saConservation spaceConservation sxMeter sxExact sxOn_frame sxOn_denied sw_sub_wrap sbxPeriod srStore_outside sorgAppend spInfiniteWork spStable exReturned exDeniedFault pxSatisfies pxReturns pxFinishes pxWithin",req)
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
