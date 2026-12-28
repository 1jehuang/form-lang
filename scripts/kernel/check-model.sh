#!/usr/bin/env bash
# Native closure gate for every checked system link. The calling
# publisher pins this file; this file pins every proof input and adapter.
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
inputs() (
  cd "$root"
  sha256sum -- FormLang/{BinNat,BinNatLeaf,BulkCopyNat,EffectTape,EffectTapeLaws,Equality,ImageFold,IsaCost,IsaResource,IsaResourceOrder,MachineEvent,MachineEventLaws,ModelIndex,NatArith,NatArithLeaf,NatDivMod,NatInt,NatIntLeaf,NatLin,NatMinMax,Native,PList,PListLeaf,Program,ProgramAccount,ProgramBase,ProgramBound,ProgramBoundLaws,ProgramBudget,ProgramBudgetLaws,ProgramCharge,ProgramChargeLaws,ProgramChargeScalar,ProgramChargeVector,ProgramFootprint,ProgramFootprintLaws,ProgramImage,ProgramPrefix,ProgramPrefixBound,ProgramPrefixBounds,ProgramPrefixContracts,ProgramPrefixLaws,ProgramProgress,ProgramProgressLaws,ProgramResult,ProgramScalar,ProgramTight,ProgramTotal,ProgramTraffic,ProgramTrafficLaws,ProgramUntilComplete,ProgramUntilSound,ProgramUse,ProgramUseLaws,ProgramVector,ProgramVisitBound,ProgramVisits,ProgramWalk,ProgramWalkLaws,SystemAccess,SystemAccessLaws,SystemAccount,SystemAssembly,SystemBits,SystemBitsLaws,SystemDependency,SystemDependencyLaws,SystemDerivation,SystemEncoder,SystemEncoding,SystemEncodingLaws,SystemExample,SystemExec,SystemExecFrame,SystemExtent,SystemFieldJoin,SystemFields,SystemHistory,SystemImage,SystemImageLaws,SystemInstruction,SystemJoin,SystemLayout,SystemLink,SystemLinkLaws,SystemLow,SystemLowAction,SystemLowControl,SystemLowExample,SystemLowGuard,SystemLowImage,SystemLowRam,SystemLowStep,SystemLowTrace,SystemModel,SystemModelLaws,SystemPrefix,SystemPrefixLaws,SystemProgress,SystemProgressLaws,SystemProtection,SystemRam,SystemRamLaws,SystemRecipe,SystemRegisters,SystemRegistersLaws,SystemRelative,SystemRelativeLaws,SystemRunner,SystemSettlement,SystemSettlementLaws,SystemSpace,SystemSpaceLaws,SystemTapeAccount,SystemTapeMeter,SystemText,SystemTextPolicy,SystemUse,SystemUseLaws,SystemWord,SystemWordLaws,SystemWork,TsoBase,TsoLogic,X64Isa}.form \
    bootstrap/host.txt scripts/kernel/recipes/Recipe{Alu,Call,Control,Memory}.form \
    scripts/kernel/{Recipes.awk,Coverage.awk,check-recipes.sh,Templates.awk,LinuxRows.awk,LinuxSites.awk,Work.awk,RawWork.awk,Effects.awk,Model.awk,Operands.awk,QuoteModel.awk,check-image.sh,check-work.sh,check-raw-work.sh,check-effects.sh,LinuxEvents.awk,check-linux-events.sh,check-builder.sh,Words.form,BuildABI.form,BuildEncoding.form} | sha256sum
)
verify() {
  local work
  work=$(inputs)
  [[ ${work%% *} == 3c87ea2cdb3d1100efbc30186970c34c1082b192009cdfa14298abd4cc420125 ]] || { echo 'Form: missing or changed work evidence' >&2; exit 1; }
}
verify
bash "$src/check-recipes.sh"
if [[ $# == 1 && $1 == --preflight ]]; then
  # An existing receipt in the caller's working directory cannot satisfy this build.
  d=$(mktemp -d "${TMPDIR:-/tmp}/form-preflight.XXXXXXXX")
  trap 'rm -rf -- "$d"' EXIT
  (cd "$d"; "$root/form" --check "$root/FormLang/ModelIndex.form") | awk '$1=="checked" && $3=="by" && $4=="term" {got[$2]=1}
     END {split("paAccounted sqFrom sqAccounted sdStable sdDemoPending sdDemoCharge ppPrefix ppWork ppStable puRoleReplayCorrect prTightExact prTightBound pxExact pxReadsBill pxWritesBill meImageBytes meWidth_f meWidth_g meWidth_y meWidth_z meWidth_n etSteps etReads etWrites spProjection saComposition saConservation spaceConservation sxMeter sxExact sxOn_frame sxOn_denied sw_sub_wrap sbxPeriod srStore_outside sorgAppend spInfiniteWork spStable srSplit srByte_bound siExact siAppendIp siFault siReturn siBadReturn siTextAppend siTextAddress siObserved exReturned exDeniedFault pxSatisfies pxReturns pxFinishes pxWithin suProjection suDecompose sdConserve sdRunConserve sdBound pxConservation pxUpper seTextAppend seLinkedText seObserved seLookupStart seJumpAcross seInteriorMiss encComplement encU64Low encSlotConservation encForward32 encBack32 encWrap encWrap32 selPlace selTag selBytes selMeter selMemory selCallOperand selSlot selImmediate selJump selCall selReturn selBadReturn lrCompileExact lrCompile sjRead sjPage sjJoin sjRebuild sjLink sjObserved tmFrom tmCallFetch tmPastFetch sgAgreement sgReady shPrice shSplit shFrom szLinked szFrom szChanged syRead syOnly syFrame syFrom syAdjacent syStraddle trSite trRead trResult trOne trSame sgContext sgDirect sgVisible loLoad loStore loGuardRead loGuardGate loAllows loGranted loOn loAdvance loStep loRun loCharge loPeak loVisible loReport loRestrict loGates loTransport loSealed loFrom loExLeak loExProtected scSpan scTicks scBytes scJoin scLinked stObserved stFrom stContinuous lcAssemble lcMode lcIssue lcEmpty lcCons lcBoundary lcJoin lcExact slabJoin slabProgram slabGuard slabCosts slabAt slabDone slabMerge slabFinish",req)
          for (i in req) if (!got[req[i]]) {print "missing model proof " req[i] > "/dev/stderr"; exit 1}}'
else
  # check-model.sh ELF WORK [NEW-MODEL [NEW-SOURCE-DIRECTORY]]
  # Omission suppresses copies only: always construct and check the map.
  [[ $# -ge 2 && $# -le 4 && -s $1 && -s $2 ]]
  d=$(mktemp -d "${TMPDIR:-/tmp}/form-image.XXXXXXXX")
  d=$(cd "$d" && pwd)
  trap 'rm -rf -- "$d"' EXIT
  seal=$(sha256sum -- "$root/form" "$1" "$2")
  bash "$src/check-raw-work.sh" "$1" "$2" --sites 3>"$d/raw"
  bash "$src/check-work.sh" "$1" "$2" --sites 3>"$d/ordinary"
  bash "$src/check-effects.sh" "$2"
  bash "$src/check-image.sh" "$1" "$2" "$d"
  [[ $(sha256sum -- "$root/form" "$1" "$2") == "$seal" ]]
  verify
  if (( $# >= 3 )); then
    if (( $# == 4 )); then
      mkdir -- "$4"
      cp -t "$4" -- "$d/source/"*.form "$d/source/"{pages,expected,units}
    fi
    # Never follow an existing path or overwrite a previous build.
    ln -T -- "$d/image" "$3"
  fi
fi
verify
