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
awk -f "$here/Induction.awk" "$src/Architecture.form"
awk -f "$here/Prelude.awk" "$root/bootstrap/host.txt" Invariant.form Capability.form
awk -f "$here/Install.awk" units > AccessImage.form
awk -v loans=1 -f "$here/Install.awk" units > LoanImage.form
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
# Check the trap call and all direct transfers in the scheduler, slot,
# self, restore and handoff procedures against the same SeImage sites.
# Require these bindings in the already-authenticated source closure;
# the other Task code remains covered by the guest contract.
awk '
    $1=="import" && NF==2 && $2=="ScheduleFlow" {plan++}
    $1=="import" && NF==2 && $2=="TaskFlow" {lookup++}
    $1=="import" && NF==2 && $2=="HandoffLaw" {handoff++}
    $1=="system" && NF==3 && $2=="implements" && $3=="Architecture" {profile++}
    $1=="proc" && NF==3 && $2=="taskSchedule" && $3=="frame" {entry++}
    END {exit !(plan==1 && lookup==1 && handoff==1 && profile==1 && entry==1)}' "$src/Task.form" &&
    awk '$1=="import" && NF==2 && $2=="HandoffFlow" {flow++}
         END {exit !(flow==1)}' HandoffLaw.form || {
    echo 'Form: missing live scheduler binding' >&2; exit 1;
}
# One root per unit avoids exceeding the native term arena.
awk -f "$here/SweepLink.awk" "$src/Architecture.form" "$work" pages expected "$model"
[[ -s sweep.units ]]
edges=0
while read -r unit; do
    [[ $unit =~ ^SweepImage[0-9]+$ ]]
    mapfile -t names < "$unit.roots"
    (( ${#names[@]} > 0 && ${#names[@]} % 2 == 0 ))
    require_terms "$unit.form" sqSite "${names[@]}"
    edges=$((edges + ${#names[@]} / 2))
done < sweep.units
# Check every linked instruction of both mutators, not just their seven
# heap stores. Bind the call target, conditional branches and operands.
awk -f "$here/LoanLink.awk" "$src/Architecture.form" "$work" pages expected "$model"
[[ -s loan.units ]]
sites=0
while read -r unit; do
    [[ $unit =~ ^LoanSite[0-9]+$ ]]
    mapfile -t names < "$unit.roots"
    (( ${#names[@]} > 0 && ${#names[@]} % 2 == 0 ))
    require_terms "$unit.form" sqSite "${names[@]}"
    sites=$((sites + ${#names[@]} / 2))
done < loan.units
(( sites == 113 )) || { echo 'Form: incomplete linked loan proof' >&2; exit 1; }
# The site counts alone do not establish execution. Check both complete
# clear/count windows, and each heap-store row including its setup.
[[ -s loan.runs ]]
declare -A row_proofs=()
while read -r unit; do
    [[ $unit =~ ^LoanRun[0-9]+$ ]]
    mapfile -t names < "$unit.form.roots"
    (( ${#names[@]} > 0 ))
    for name in "${names[@]}"; do
        [[ $name =~ ^lq(Run|Window)[0-9]+$ && ! -v row_proofs[$name] ]]
        row_proofs[$name]=1
    done
    require_terms "$unit.form" woHolds woCarrier woType woLast wpAt wrK wrB wrC wrU wrField whThree \
        wrRun wgSite wgRead wgMove wgRow wrContext wrOperand wwStart wwWindow wwAll wcReload wcExact wcPair wcContext "${names[@]}"
done < loan.runs
# Local ordinals in the fixed 113-instruction pair, independent of placement.
expected_rows=(lqRun28 lqRun31 lqRun49 lqRun85 lqRun88 lqRun98 lqRun101 lqWindow28 lqWindow85)
for name in "${expected_rows[@]}"; do
    [[ -v row_proofs[$name] ]] || { echo "Form: missing loan execution proof $name" >&2; exit 1; }
done
(( ${#row_proofs[@]} == ${#expected_rows[@]} ))
printf 'Form: 7 linked loan writes, carrier cleared at every prefix from tick 3 through 6 in both updates\n'
# All five interpretations import the admitted guest's ScheduleFlow.
require_terms SweepGuard.form sqGuardBorrow sqGuardStop
require_terms SweepTimeout.form sqExpired sqEarly sqUndated
require_terms SweepRetry.form sqrRetired sqrSuccess
require_terms SweepExhaust.form sqeWalk sqExhaust
require_terms SweepDelivery.form sqMod sqSmall sqBorrow sqStopped sqReady sqDeferred sqFate \
    sqActiveOK sqProbeOK sqLast sqEarlier sqWalkOK sqHeaderOK sqChecked sqBound sqPositive \
    sqIdleFull sqIdleOnce sqBudgetOnce sqPaid sqAtOrder sqAtBound sqVisible sqcCycle sqcUnique \
    sqNoRepeat sqCover sqWrap sqUniquePass sqEverySlot sqRoundTrip
# Include the live PTS4 setup and the eligibility consequences. A pass
# can end early. The general theorem also works on paired turns when
# the next predecessor is the last slot visited.
require_terms SweepLimit.form sqEntryRetires sqEntryLog sqEnter sqInChain sqCanServe sqServeFate \
    sqUnder sqServedOut sqJoinAim sqReachAim sqRespondProbe sqRespond sqPassService sqResponse \
    sqBeforeIdle sqNoIdle sqStartExact sqStartAwake sqWindowStep sqWindow sqService sqProgress sqPassBound
require_terms SweepExample.form sqSampleExact sqServedExample sqUniformReady sqExampleReads sqExampleEligible sqExampleService
# For a stable unpaired table derive this predecessor from the live
# record write, self lookup, re-entry and handoff (or direct sweep jump).
require_terms HandoffLaw.form HandoffChecked HandoffTurnChecked HandoffCompletionChecked
require_terms CursorService.form caByChoice caPointer caCurrent caOutside coRound crCurrent \
    chBranch chTrace chPaired chSame ciPublishes ciStart ciLocate ciIndex ciFrom cnWalk cnPass cpPoints \
    cvLength cvWhere cvExtend cvLinked cvService cvPassBound
require_terms CursorExample.form cwPass cwLength cwSteady cwSpace cwRotation
printf 'Form: scheduler pass, %d linked transfers, 256 slots, no repeats before idle\n' "$edges"
printf 'Form: scheduler service under persistent eligibility and cursor continuity\n'
printf 'Form: unpaired stable-table cursor derived from lookup, restore, re-entry and handoff\n'
# The inserted obligations use the templates matched above. Check their
# library rules, the monotone lease, three reads and seven client writes.
require_terms Invariant.form ArchInit ArchPres ArchClose ArchJoin ArchSeqSafe
require_terms CapabilityRules.form cpAdd cpLe cpFits cpEqual cpRead cpWrite cpLast cpWrap cpHanded \
    cpNoRepeat cpNoLiveReturn cpUnframe cpSpentRead cpSpentWrite cpSpentRelease cpSpentGive
require_terms AccessTicket.form ls_acquire ls_transfer ls_release ls_exclusive ls_frame ls_history ls_stale \
    ls_no_double_release xbRead xbWrite xbMove xbReborrow xbScoped xbReject xbInterrupted xlScope xlRead \
    xlWrite xlNoWrite xlStale xlSpent xlRevoked xtAt xtClient
require_terms AccessFutex.form xftScope xftTimeBody xftTime xftCompareBody xftCompare
require_terms LoanImage.form slabMerge slabFinish sdStopSafe sdSafe sdShutdown adPreserve adDrop alProtocol alFirst alReached alLift \
    lbBefore lbAfter lbObserve lbOverlap lbInside lbBounds lbLayout lbEffect lbPreserve lbFrame lbProtocol \
    liSpine liWordsDone liPublish liFresh liReuse llLayout llLeft llRight ltOutput liBoot \
    lcRead lcBlankRead lcTake lcBlocked lcDrop lxFarLeft lxFarRight lxTakeSpine lxDropSpine lxDispatch \
    lxInvalidated lxTake lsOneSafe lsFrame lsIdle lxDrop lySingle lyObserve lyCalls lyBoot lyGood \
    lfRun lfPrefix lfHigh lpObserve lpSingle lpSafe lpClear lpGrant lgWrite lgFrame lgStep lgCount lgCarrier \
    luAny luElse luClear luCount luRecord luClose luRow sgGuarded lyFrame \
    lzObserved lzLeft lzRight wcUse lzTicks lzWindow lyLifetime lyEvery lySystem \
    erSelected kaStart kaSim kaRun kaRx lhSplice lhCut lhSystem lyAdmit admittedLoans
require_terms AccessClients.form xGrant xGrants xcSlice xrTake xtCheck xtLoad xtSafe xuSafe xConsume xClients
require_terms AccessImage.form imWhole0 ahShape alFloor alTop amMask axExact ayMask azFirstPass azSecondReject \
    auSweep abBad abEmpty abSound abComplete adSpan xGrant xGrants atTape adLive ajLive awSlotExact akEffects \
    afExact afSuccess aqDenied afaultExact afaultRetry agFetch agExact akRead akWrite auReflect aeRound \
    brExact brRead bdTail bpRest bfLast bfByte bfFrame bfReadback bqEntry bmSlot bmGrant bmExact bmRetry \
    auWrites anExact ajRetry fitAddress fitUnit fitEnd svRun svByteStep svLinked svText svArch svArchByte \
    viInstall viStock viFixed viChanging viTogether \
    agStock arNarrow erStore erOn erEval erMachine erSelected erNarrow erStep kfOutside kfLoaded kfTransfer kfFetch kfRunner \
    kaStart kaPreserve kaInvariant kaSim kaResident kaRun kaRx kaExact kaWrite kaAllows kaBound kaGap kaSeparate kaDenied \
    krPlaced krExact krTick krRuns krHistory kiFrom kiStock kiHistory kiSystem kiAdmit admittedAccess
printf 'Form: loaded supervisor, RAM fetch histories and live userOk byte protection under raw/IRQ frames\n'
printf 'Form: loan protocol including nested shutdown, disjoint RAM frame; trace lifting under simulation\n'
printf 'Form: resident text and both rings after publication on one boot history under decoded suffix grants and raw/IRQ contracts\n'
printf 'Form: loan lifetime, fresh and reused pairs, both rings at every modeled store, %d linked instructions\n' "$sites"
printf 'Form: capability arithmetic, scoped tickets, installed runner text invariant under raw/IRQ frames\n'
printf 'Form: supervisor access proof, %d units at 0x10000c\n' "$(( $(wc -l < units) - 1 ))"
