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
# The same invocation has already admitted the Linux launcher. Bind it
# again here by executable, ledger, origin and the actual section bytes.
host=${elf%/*}/form-kernel
hwork=$host.host.work
hmodel=$host.host.model
for item in "$host" "$hwork" "$hmodel"; do
    [[ -f $item && -s $item && ! -L $item ]] || { echo 'Form: missing launcher evidence' >&2; exit 1; }
done
himage=$(sha256sum < "$host")
hreport=$(sha256sum < "$hwork")
awk -v image="${himage%% *}" -v report="${hreport%% *}" '
  NR==1 {ok=($0=="form-model 1 " image " " report)}
  NR==2 {ok=ok && $0=="text 401000 74107 0 16940"; exit}
  END {exit !(NR==2 && ok)}' "$hmodel" || {
    echo 'Form: wrong launcher or origin for access proof' >&2; exit 1;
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
    local root_file=$1 log=$1.checked
    shift
    local job=${root_file%.form} size count
    case $job in
        Host|Launch|Lift|Crest|Origin|Landing|World|March|Mast|Muse|Maple|Node|Nexus|Optic|Onset|Orbit|Pageant|Purge|Parade|Quiver|Query|Quorum|Quest|Yonder|Yam|Yawn|Yardstick|Yule|Yale|Yield|Zest|Zinc|Zenith|Zen|Fuse[0-9]*|CheckedKernel|InstalledPort|Admission|Tables|Start|Dispatch|Bare|Limit|Bytes|Chart|Trail|Fleet|Flight|Crate|Dock|Draw|Wash|Spring|Bend|Brook|Bay|Wave|Hoist|Quartz|Bridge|Syntax|Atlas|Receipt[0-9]*|Shore|Whole|Jet|Routes|Kite|Jetway|Kestrel|Keep|Jade|Jewel[0-9]*|Provider[0-9]*)
            # --proof-frame always produces the checked term tape, not
            # just a replayed log. Bound its binary envelope independently.
            "$root/form" --proof-frame "$root_file" "$job.terms" > "$log" || { tail -4 "$log" >&2; exit 1; }
            size=$(wc -c < "$job.terms")
            read -r count < <(od -An -N8 -tu8 "$job.terms")
            [[ $count =~ ^[1-9][0-9]{0,5}$ ]]
            (( count <= 524288 && size == count*16+8 ))
            od -An -v -j8 -w16 -tu8 "$job.terms" | awk -v count="$count" -v job="$job" -f "$here/Frame.awk" "$log" - > "$job.shape"
            ;;
        *) "$root/form" --check "$root_file" > "$log" || { tail -4 "$log" >&2; exit 1; } ;;
    esac
    awk -v names="$*" '
      $1=="checked" && $3=="by" && $4=="term" {got[$2]++}
      END {
        split(names, req)
        for (i in req) if (got[req[i]]!=1) {print "missing access proof " req[i] > "/dev/stderr"; exit 1}
      }' "$log"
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
# Close the *entire* direct transfer set and each userOk probe on the
# same pages. Neither the work ledger nor the linked model gets to choose
# the expected probe operands. Compare the independent inventories before
# starting Form; the lists of term names are not certificates.
awk -f "$here/SweepLink.awk" "$src/Architecture.form" "$work" pages expected "$model"
awk -f "$here/EntryLink.awk" "$src/Entry.form" pages expected "$work" "$model"
awk -v src="$src" -f "$here/GuardLink.awk" "$src/Architecture.form" "$work" "$model" > guard.sites
awk -f "$here/GuardImage.awk" pages expected "$model" guard.sites
read -r edges direct calls probes branches rawCalls extra < sweep.metrics
[[ -z $extra && -s sweep.units ]]
read -r jumps cond far exported extra < entry.metrics
[[ -z $extra && -s entry.units ]]
(( exported == rawCalls && jumps > 0 && cond > 0 && far == 1 ))
rawBranches=$(( jumps + cond + far ))
read -r checkedProbes callers modules fixed variable mode forwards decisions extra < guard.coverage
[[ -z $extra ]]
read -r operands added extra < guard.metrics
[[ -z $extra ]]
(( edges > 0 && direct == calls + branches + rawCalls && calls >= probes && probes > 0 ))
(( probes == checkedProbes && probes == fixed + variable && probes == forwards + decisions ))
(( callers >= modules && modules > 0 && operands > 0 ))
awk -v probes="$probes" -f "$here/Returns.awk" "$model" guard.sites > JettyDirect.form
awk -v probes="$probes" -f "$here/Jade.awk" pages expected "$model" guard.sites
(( added == $(wc -l < guard.units) ))
awk -v expected="$operands" -v probes="$probes" '
    NF!=7 || (NR>1 && $1<=last) {bad=1}
    {last=$1}
    $4!~/^[CIJH]$/ {n++}
    $4=="m" {stores++}
    END {exit (bad || n!=expected || stores<probes)}' guard.sites
cat sweep.units guard.units entry.units > all.units
awk 'NF!=1 || $1!~/^(Sweep|Entry)Image[0-9]+$/ || seen[$1]++ {exit 1}' all.units
mapfile -t units < all.units
(( ${#units[@]} > 0 ))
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
# Call argument transfer, reply decoding, slot round-trip and the
# direction of the final branch, including the forwarding case.
require_terms GuardContract.form goRdi goRsi goRdx goIp goTarget goCommitted goSpillIp goCallIp \
    goIsStored goIsReloaded goRound goAfterRegs goStores goBranchTaken goBranchDest goForward goOutcome \
    goGrant goDeny ghIntake ghExit ghReply ghLaw ghGuarded ghForwarded
require_terms AccessFutex.form xftScope xftTimeBody xftTime xftCompareBody xftCompare
loan_terms=(slabMerge slabFinish sdStopSafe sdSafe sdShutdown adPreserve adDrop alProtocol alFirst alReached alLift \
    lbBefore lbAfter lbObserve lbOverlap lbInside lbBounds lbLayout lbEffect lbPreserve lbFrame lbProtocol \
    liSpine liWordsDone liPublish liFresh liReuse llLayout llLeft llRight ltOutput liBoot \
    lcRead lcBlankRead lcTake lcBlocked lcDrop lxFarLeft lxFarRight lxTakeSpine lxDropSpine lxDispatch \
    lxInvalidated lxTake lsOneSafe lsFrame lsIdle lxDrop lySingle lyObserve lyCalls lyBoot lyGood \
    lfRun lfPrefix lfHigh lpObserve lpSingle lpSafe lpClear lpGrant lgWrite lgFrame lgStep lgCount lgCarrier \
    luAny luElse luClear luCount luRecord luClose luRow sgGuarded lyFrame \
    lzObserved lzLeft lzRight wcUse lzTicks lzWindow lyLifetime lyEvery lySystem \
    erSelected kaStart kaSim kaRun kaRx lhSplice lhCut lhSystem lyAdmit admittedLoans)
# As for the installed kernel, retain the complete declaration closure
# of the linked claim and every independently required intermediate term.
awk -v root=loans -v required="${loan_terms[*]}" -f "$here/Cut.awk" > CheckedLoans.form
require_terms CheckedLoans.form "${loan_terms[@]}"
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
# Generated only from the ELF that supplied the authenticated text. No
# other ELF profile is silently accepted by this fixed-address proof.
awk -f "$here/ElfExtent.awk" units BoundSize*.form > ElfExtent.form
od -An -v -tx1 -N 532568 "$elf" | awk -f "$here/ElfPayload.awk" > ElfPayload.form
# The same first-block and aggregate port types are used by all three
# proof units. Do not pass independently chosen contents or an opaque
# length across this cut. The extra input at slot zero is the real Entry
# prologue, not a hypothesis that the machine can take a step.
awk -v image=1 -f "$here/Install.awk" units > InstalledPort.form
require_terms InstalledPort.form imWhole0 geExtent geFirstSize geFirstEntry guFrontPair gePack admittedPort
kernel_terms=(geHeaders geMagic geHSize geBSize geRSize geDSize \
    geOrder geInRam geContent gePair geUnused geLoaded geBasis geBooted geFixed geConclude geInstall geImage \
    gmSameCheck gmSameWalk gmSameGrant gmPeeks gmPeeked gmRecover gmAccepted gmResident gmGate \
    gmIdentity gmDirect gmHidden gmStrong gmField gmPage gmRange gmAccess gmRecord gmTrace gmCurrent \
    guDecoded guValue guWidth guValid guWrites guTick guRun guClear guPlace guSteps guReach guFinal guInstall admittedGlobal \
    gbCut gbFetch gbAgree gbMiss gbExact gbPair gdInit gdLoaded gdOne gdSync gdBoth gdResident \
    gxFrameStep gxFrameRaw gxFrameIrq gxLowRaw gxLowIrq gxDenied gxAllowed gxMoved gxFaultAtomic gxRetry \
    gpGate gpRead gpHidden gpText gjLow gjHighAlias gjCanonical gjFloor gjUpper gjLimit gjChecked gjEvery ggCheck gfLow gfHigh \
    grRun grActive gbuAll grCompare gopLaw gaOrd gaUse gaIrq gaTransfer gaStep gaUnder gaAll gaTrace gwRights gwTrace \
    gprRun gprSame gprTrace gprCompare gkFrom gkMachine \
    gvWide gvOpen gvChoose gvBus gvRaw gvIrq gvOrdinary gvSync gvStep gvOne gvBoth gvPrefix gvHorizon \
    gvMore gvStop gvEither gvClean gvDenied gvRefutes gvLegal gvBefore gvOutcome gvPublic gvPublicPass \
    gvLaw gvLook gvTwin gvTransfer gvPair gvInstall gvBoot admittedErasure admittedEntry installedKernel)
awk -v root=kernel -v required="${kernel_terms[*]}" -f "$here/Cut.awk" > CheckedKernel.form
require_terms CheckedKernel.form "${kernel_terms[@]}"
# The two inputs are both checked above. Assemble their actual application
# in a fresh source module. Only drop unused declarations; the checker
# checks the remaining bodies and Bind compares terms with the originals.
awk -v apply=1 -f "$here/Install.awk" units > Apply.form
awk -f "$here/Cut.awk" > Admission.form
require_terms Admission.form installedKernel admittedPort installedImage
# A second checked application has its own full reset closure. It uses
# exactly the same subjects, proof arguments and ordered admittedPort.
awk -v apply=reset -f "$here/Install.awk" units > ApplyReset.form
awk -v root=reset -f "$here/Cut.awk" > Tables.form
require_terms Tables.form rzEdge20 rzEdge22 rzEdge24 rzEdge26 rzEdge32 rzEdge40 rzEdge84 \
    rzIssue rzDecode rzDevice rzFlags rzTinyStep rzWideStep rzInduct rzStart rzBuild rzAppend \
    rzApart rzFilled rzUnchanged rzRead rzKeep rzFrame rzTables rzLeavesOK rzDirsOK rzBss rzNoWX \
    rxReadAll rxExecutable rxLinked rxAccept rxLoad installedReset admittedPort installedTables
# Privileged entry is executed up to the first compiled call. The
# post-Entry laws consume the three slices of that exact same slab.
start_terms=(eiPermissions eiIssue eeInvoke eeAt41 eeAt124 epDo41to77 epDo85to124 ea41to77 \
    ejLong ejReturn ejCall erIter erRound erFillAll ecEnterStep etContents ehReady ehVisible efBoot installedEntry)
awk -v root=start -v required="${start_terms[*]}" -f "$here/Cut.awk" > Start.form
require_terms Start.form "${start_terms[@]}"
dispatch_terms=(dcAll ddPlan dmPrefix dmOne dmRecover ddRecover ddLink ddAt ddOne ddRun \
    ddEvents ddBudget ddCompare ddFrame ddRuntime ddRoutes installedDecoder wdWindows \
    ewCalled ewTaken ewReject ewReturnIp ewJumpBoot ewStartBoot ewJumpOk ewStartOk \
    ewJumpPages ewStartPages eoTick wdStarts wdCode wdEmit wdReturn \
    wiBegin wjNested wzRefuse wzLaw wrRIP wrPair wbArgs wbStack wbReach wbLaw wbCode installedDispatch)
awk -v root=dispatch -v required="${dispatch_terms[*]}" -f "$here/Cut.awk" > Dispatch.form
require_terms Dispatch.form "${dispatch_terms[@]}"
# Extract all 37 steps including both real returns, compare the Sys result
# for arbitrary continuations, and require full-width byte bounds.
limit_terms=(pjCode pkLimit pkSource pkAllowed pkYes pkFits pkBytes pkTooWide pjMeaning pjInstalled installedLimit)
awk -v root=range -v required="${limit_terms[*]}" -f "$here/Cut.awk" > Limit.form
require_terms Limit.form "${limit_terms[@]}"
byte_terms=(bnCode btReturnAddr bqCall bqReturn btAfter btLength btEntry btLaw btBoth installedBytes)
awk -v root=bytes -v required="${byte_terms[*]}" -f "$here/Cut.awk" > Bytes.form
require_terms Bytes.form "${byte_terms[@]}"
chart_terms=(tcImage tpJump tkStart tfStart snCode rnCode rfCode ruCode tpFull installedChart)
awk -v root=chart -v required="${chart_terms[*]}" -f "$here/Cut.awk" > Chart.form
require_terms Chart.form "${chart_terms[@]}"
trail_terms=(rcDoLook rcDoRead rcIssueFill rcResumeFill rcGranted rcIteration trRun trSpan trPaid trGuard installedTrail)
awk -v root=trail -v required="${trail_terms[*]}" -f "$here/Cut.awk" > Trail.form
require_terms Trail.form "${trail_terms[@]}"
fleet_terms=(flEntry flAt flBack flPc fcCode ftCode feCode frRun flCode installedFleet)
awk -v root=fleet -v required="${fleet_terms[*]}" -f "$here/Cut.awk" > Fleet.form
require_terms Fleet.form "${fleet_terms[@]}"
flight_terms=(fgEntry fpAll fgRestore fgCode fbKind fbCall fbLookup fbAccess fbMachine fbLaw flRam frDevice flBare installedFlight)
awk -v root=flight -v required="${flight_terms[*]}" -f "$here/Cut.awk" > Flight.form
require_terms Flight.form "${flight_terms[@]}"

# Prove that the ordinary opcodes, the complete boot/handler prefix and
# all stack charges are recoverable from the same physical text alone.
awk -f "$here/Grammar.awk" "$model" units
bare_terms=(vpPort vpBlank vpMain vpWhole vrRead vrLoads ddPlan ddRun ddRuntime \
    vsIndex vsExact vsTwin vsReport vsLimit vsLegal vsAgree vsTraces vsLoaded vsMatch vsEqual vsAudit vsRuntime vsResume installedPure)
awk -v root=physical -v required="${bare_terms[*]}" -f "$here/Cut.awk" > Bare.form
require_terms Bare.form "${bare_terms[@]}"
awk -v root=syntax -f "$here/Cut.awk" > Syntax.form
require_terms Syntax.form vrSeal admittedSyntax
# The joint proof is a genuine higher-order term, with all application
# sites rechecked by Form. Bind supplies only identically typed checked
# proof functions and the precise ordered subjects to that term.
awk -f "$here/Windows.awk" units BoundSize*.form > InstalledWindows.form
awk -v root=atlas -v required='tpEmpty ewGrow tpJoin flJoin admittedWindows' -f "$here/Cut.awk" > Atlas.form
require_terms Atlas.form tpEmpty ewGrow tpJoin flJoin admittedWindows
# Each auxiliary proof has a concrete, previously checked subject, not
# merely a slab with the right length. Bind compares their whole closure.
crate_terms=(rdrCode rdwCode rdmCode djHelpers installedCrate)
awk -v root=crate -v required="${crate_terms[*]}" -f "$here/Cut.awk" > Crate.form
require_terms Crate.form "${crate_terms[@]}"
dock_terms=(djJump djRaw djTake djCaller rdpCode rdfCode diRun djCode installedDock)
awk -v root=dock -v required="${dock_terms[*]}" -f "$here/Cut.awk" > Dock.form
require_terms Dock.form "${dock_terms[@]}"
draw_terms=(dmFrom dmMaskRead dmWrite dmPermit dmMake diDevice dfYes dfEmpty dfPhys duStore dfPublish dfRun
    djRead djWrite djPermit djMake djFill djBody drRequest drExecute drFill drLaw drBare installedDraw)
awk -v root=draw -v required="${draw_terms[*]}" -f "$here/Cut.awk" > Draw.form
require_terms Draw.form "${draw_terms[@]}"
wash_terms=(zzJump zzRaw zzByte zzPlus zkCode zaCode ukCode szCommit szFilled wzView installedWash)
awk -v root=wash -v required="${wash_terms[*]}" -f "$here/Cut.awk" > Wash.form
require_terms Wash.form "${wash_terms[@]}"
spring_terms=(szErased xqErase xqBranch xqFormula xqMatch xqInitial xqResult wsShow zoClear wsReadback jn6006 jn834 jnAlloc jnTake jnWhole xqSupply installedSpring)
awk -v root=spring -v required="${spring_terms[*]}" -f "$here/Cut.awk" > Spring.form
require_terms Spring.form "${spring_terms[@]}"
bend_terms=(xrCode xlCode xcCode bhFit102211 bhFit102295 beView installedBend)
awk -v root=bend -v required="${bend_terms[*]}" -f "$here/Cut.awk" > Bend.form
require_terms Bend.form "${bend_terms[@]}"
brook_terms=(xhCode xtCode bhFit102412 bhFit102451 bhFit102481 bhFit102485 bgView installedBrook)
awk -v root=brook -v required="${brook_terms[*]}" -f "$here/Cut.awk" > Brook.form
require_terms Brook.form "${brook_terms[@]}"
bay_terms=(bcFrame bcChain bcFull bhDebit bhCheck bhTriple bhFetch bhWrite bhSend bhGrow bhReject bhReuse bhFall bhStart bhAnswer bhFront bhTail bhLaw bySupply
    bvHead bvChain bvRead bvOpen bvPopped bvExact bvMatch buClassify buOlder buReserve buEither bvShow bvResultAll installedBay)
awk -v root=bay -v required="${bay_terms[*]}" -f "$here/Cut.awk" > Bay.form
require_terms Bay.form "${bay_terms[@]}"
wave_terms=(szDevice bhRooms wvCase wvEnough wvAdmit wvReal wvLo wvRoom wvPool wvGuard wvLaw wvBare installedWave)
awk -v root=wave -v required="${wave_terms[*]}" -f "$here/Cut.awk" > Wave.form
require_terms Wave.form "${wave_terms[@]}"
receipts=()
for id in 0 402 5254 5688 6154 102125 102125Tail; do
    block=${id%Tail}
    awk -v root=receipt -v id="$id" -v required="imBlock$block djPort$id" -f "$here/Cut.awk" > "Receipt$id.form"
    require_terms "Receipt$id.form" "imBlock$block" "djPort$id"
    receipts+=("Receipt$id.shape")
done
awk -v mode=dock -f "$here/Windows.awk" units BoundSize*.form > InstalledShore.form
awk -v root=shore -v required='tpEmpty ewGrow djLeaf wzLeaf admittedDock' -f "$here/Cut.awk" > Shore.form
require_terms Shore.form tpEmpty ewGrow djLeaf wzLeaf admittedDock
awk -v apply=os -f "$here/Install.awk" units > ApplyOS.form
hoist_terms=(hcLoad hcPad hcRam hcAfter hcPrefix hcAllow installedHull haLow haPage haRead haWrite haProbe haPoint hrMeter hrPass hrStock hrLift \
    qzStops qzPass qzDrop qzStrict qzLater qpVisit qpEarliest qpClear qpMeter hnAlive hnRam hnLook hnRead hnGuard hkFirst hkText hkDenied hkOrigin \
    hqIn hqBack hqReject hqCode hqApply hqEdge hqDirect hqCalls hqBefore hqSystems installedHoist)
awk -v root=hoist -v required="${hoist_terms[*]}" -f "$here/Cut.awk" > Hoist.form
require_terms Hoist.form "${hoist_terms[@]}"
quartz_terms=(qpRead qpWalk qdLift qdSearch qdTable qmPair qmWord qmHit qmBlocked qmCause qmEvidence qmLost \
    qmExtract qmTop qmWidth qmMiss qmLife qjExit qjEnd qjLater qjUnique qjFirst qjAnswer qjCalls jjVerified jjUse installedQuartz)
awk -v root=quartz -v required="${quartz_terms[*]}" -f "$here/Cut.awk" > Quartz.form
require_terms Quartz.form "${quartz_terms[@]}"
awk -v root=jade -f "$here/Cut.awk" > Jade.form
require_terms Jade.form admittedJade
jet_terms=(jrArgs jrSaved jrEnter jrSpilled jrDecision jrChoose jrExec jpSlot jpFields jpTest jpRead jpWrite jpTail jpCheck jpLift jpLive jpLoad jpUse
    jxOpen jmReady jxMeasured jxSystem installedJet)
awk -v root=jet -v required="${jet_terms[*]}" -f "$here/Cut.awk" > Jet.form
require_terms Jet.form "${jet_terms[@]}"
# Bind every physical reload, comparison, conditional and forwarding
# sequence to one of the authenticated direct calls on this very image.
awk -v root=routes -v required=jvCovered -f "$here/Cut.awk" > Routes.form
require_terms Routes.form jvCovered
kite_terms=(kjSafety kjRight knSides kpLaw kpScan kpFrom krDone krUse krBind krVerify krBundle)
awk -v root=kite -v required="${kite_terms[*]}" -f "$here/Cut.awk" > Kite.form
require_terms Kite.form "${kite_terms[@]}"
jetway_terms=(jqAt jqWrite jqPop jqRawRun jqRun juWord juReturn jwAlias jwCheck jwCall jwEnd jwSystem installedJetway)
awk -v root=jetway -v required="${jetway_terms[*]}" -f "$here/Cut.awk" > Jetway.form
require_terms Jetway.form "${jetway_terms[@]}"
kestrel_terms=(kePage kvTicket kvMake klAll ksLaw ksConsume kyTest kyIssue kwFindOk kwLaw kcWriter kcTrack kcHeld kcBundle)
awk -v root=kestrel -v required="${kestrel_terms[*]}" -f "$here/Cut.awk" > Kestrel.form
require_terms Kestrel.form "${kestrel_terms[@]}"
keep_terms=(kcSystem installedKeep)
awk -v root=keep -v required="${keep_terms[*]}" -f "$here/Cut.awk" > Keep.form
require_terms Keep.form "${keep_terms[@]}"
bridge_terms=(wkSavedWord wkSteps wkLow wnTables wnCaller wkSeen wkAppend wkGo installedHandoff)
awk -v root=bridge -v required="${bridge_terms[*]}" -f "$here/Cut.awk" > Bridge.form
require_terms Bridge.form "${bridge_terms[@]}"
whole_terms=(vhApply publishedOS installedOS)
awk -v root=whole -v required="${whole_terms[*]}" -f "$here/Cut.awk" > Whole.form
require_terms Whole.form "${whole_terms[@]}"
# Quote the launcher separately; its site numbers start at zero too.
# The two model consumers share only canonical recipe and digit bodies.
mkdir launcher
(
    cd launcher
    objcopy -O binary --only-section=.text -- "$host" text
    od -An -v -tx1 text | awk -v skip=0 -v recipes="$root/bootstrap/host.txt" \
        -v ledger="$hwork" -v probe=0 -f "$src/Recipes.awk" -f "$src/QuoteModel.awk" "$hmodel" -
    awk -f "$src/Coverage.awk" pages "$hmodel" > expected
)
cmp -- BoundRecipe.form launcher/BoundRecipe.form
awk -f "$here/Host.awk" launcher/units "$hmodel" launcher/Bound{Page*,Unit*,Whole,Size*,Digits}.form
mapfile -t hostUnits < launcher/units
[[ ${#hostUnits[@]} == 39 && ${hostUnits[-1]} == BoundWhole.form ]]
awk -v root=host -f "$here/Cut.awk" > Host.form
require_terms Host.form admittedHost
awk -v root=launch -f "$here/Cut.awk" > Launch.form
require_terms Launch.form launchHost
awk -v root=lift -f "$here/Cut.awk" > Lift.form
require_terms Lift.form installedLift
awk -v root=crest -f "$here/Cut.awk" > Crest.form
require_terms Crest.form lwReset
awk -v root=origin -f "$here/Cut.awk" > Origin.form
require_terms Origin.form lwFoundation
awk -v root=landing -f "$here/Cut.awk" > Landing.form
require_terms Landing.form lwFinish
awk -v root=world -f "$here/Cut.awk" > World.form
require_terms World.form joinedOS
awk -v root=march -f "$here/Cut.awk" > March.form
require_terms March.form mxLaw
awk -v root=mast -f "$here/Cut.awk" > Mast.form
require_terms Mast.form mxReset
awk -v root=muse -f "$here/Cut.awk" > Muse.form
require_terms Muse.form mxSim
awk -v root=maple -f "$here/Cut.awk" > Maple.form
require_terms Maple.form mappedOS
# Keep the arbitrary-dispatch proof and its installed application
# below the native source and action limits. Neither is a premise.
awk -v root=node -f "$here/Cut.awk" > Node.form
require_terms Node.form nxDispatch
awk -v root=nexus -f "$here/Cut.awk" > Nexus.form
require_terms Nexus.form nexusOS
# Derive active translation from actual table bytes separately from
# the prefix and boot continuations, then bind both to the same trees.
awk -v root=optic -f "$here/Cut.awk" > Optic.form
require_terms Optic.form oxCheck
awk -v root=onset -f "$here/Cut.awk" > Onset.form
require_terms Onset.form oiInstall
awk -v root=orbit -f "$here/Cut.awk" > Orbit.form
require_terms Orbit.form orbitOS
# Close the independent data-translation cache and its invalidation sites.
awk -v root=pageant -f "$here/Cut.awk" > Pageant.form
require_terms Pageant.form pgInspect
awk -v root=purge -f "$here/Cut.awk" > Purge.form
require_terms Purge.form pqFlush
awk -v root=parade -f "$here/Cut.awk" > Parade.form
require_terms Parade.form paradeOS
# Enforce cached byte and ledger agreement, including refused proposals.
awk -v root=quiver -f "$here/Cut.awk" > Quiver.form
require_terms Quiver.form qvCert
awk -v root=query -f "$here/Cut.awk" > Query.form
require_terms Query.form qyBuild
awk -v root=quorum -f "$here/Cut.awk" > Quorum.form
require_terms Quorum.form qcCut
awk -v root=quest -f "$here/Cut.awk" > Quest.form
require_terms Quest.form questOS
awk -v root=yonder -f "$here/Cut.awk" > Yonder.form
require_terms Yonder.form yjBoth
awk -v root=yam -f "$here/Cut.awk" > Yam.form
require_terms Yam.form ymLaw
awk -v root=yawn -f "$here/Cut.awk" > Yawn.form
require_terms Yawn.form ynLaw
awk -v root=yardstick -f "$here/Cut.awk" > Yardstick.form
require_terms Yardstick.form ypLaw
awk -v root=yule -f "$here/Cut.awk" > Yule.form
require_terms Yule.form yuLaw
awk -v root=yale -f "$here/Cut.awk" > Yale.form
require_terms Yale.form yvWeave
awk -v root=yield -f "$here/Cut.awk" > Yield.form
require_terms Yield.form yieldOS
awk -v root=zest -f "$here/Cut.awk" > Zest.form
require_terms Zest.form zcLaw
awk -v root=zinc -f "$here/Cut.awk" > Zinc.form
require_terms Zinc.form ziLaw
awk -v root=zenith -f "$here/Cut.awk" > Zenith.form
require_terms Zenith.form zeLaw
awk -v root=zen -f "$here/Cut.awk" > Zen.form
require_terms Zen.form zenOS
awk -f "$here/Providers.awk" units all.units > providers
mapfile -t groups < providers
(( ${#groups[@]} + 1 == $(wc -l < units) ))
# Recheck the full declaration closure for the bound slab, its generator
# and controls, all windows and all decoder rules. The complete unchanged
# quotation was checked separately by check-model.sh. Join on failure too.
check_chunk() {
    local i unit f id
    local -a names terms controls
    for ((i=$1; i<${#groups[@]}; i+=3)); do
        read -r -a controls <<<"${groups[i]}"
        id=${controls[0]}
        [[ $id =~ ^(0|[1-9][0-9]*)$ ]]
        names=("vrBlock$id" "imBlock$id" "imPort$id" "imDone$id")
        if [[ $id == 0 ]]; then
            names+=(guNext guChain guEntry guPage guFirstPage guFirstBlock guFirst rzMaterial)
        elif [[ $id == 402 || $id == 862 || $id == 5688 || $id == 6154 || $id == 7542 || $id == 8016 ]]; then
            names+=("ewPort$id")
        fi
        for unit in "${controls[@]:1}"; do
            [[ $unit =~ ^(Sweep|Entry)Image[0-9]+$ ]]
            [[ -s $unit.roots || -s $unit.guards ]]
            names+=(sqSite)
            for f in "$unit.roots" "$unit.guards"; do
                [[ -f $f ]] || continue
                mapfile -t terms < "$f"
                (( ${#terms[@]} > 0 && ${#terms[@]} % 2 == 0 ))
                names+=("${terms[@]}")
            done
        done
        awk -v root=provider -v id="$id" -v required="${names[*]}" -f "$here/Cut.awk" > "Provider$id.form"
        require_terms "Provider$id.form" "${names[@]}"
        awk -v root=jewel -v id="$id" -f "$here/Cut.awk" > "Jewel$id.form"
        require_terms "Jewel$id.form" "jmUnit$id"
    done
    for ((i=$1; i+1<${#hostUnits[@]}; i+=3)); do
        [[ ${hostUnits[i]} =~ ^BoundUnit([0-9]+)\.form$ ]]
        id=${BASH_REMATCH[1]}
        awk -v root=fuse -v id="$id" -f "$here/Cut.awk" > "Fuse$id.form"
        require_terms "Fuse$id.form" "lmUnit$id"
    done
}
awk -v n="$direct" -v m="$operands" -v r="$rawBranches" '
    $1~/^erBytes[0-9]+$/ {c++}
    $1~/^erSite[0-9]+$/ {d++}
    $1~/^sqEncoded[0-9]+$/ {b++}
    $1~/^sqEdge[0-9]+$/ {e++}
    $1~/^giBytes[0-9]+$/ {a++}
    $1~/^giSite[0-9]+$/ {s++}
    FILENAME=="all.units" {live[$1]=1; next}
    FNR==1 {split(FILENAME,f,"[.]"); if (!live[f[1]]) bad=1}
    NF!=1 || seen[$1]++ {bad=1}
    {terms++}
    END {exit (bad || n!=b || n!=e || m!=a || m!=s || r!=c || r!=d || terms!=2*(m+n+r))}' all.units SweepImage*.roots SweepImage*.guards EntryImage*.roots
jobs=()
for i in 0 1 2; do check_chunk "$i" & jobs+=("$!"); done
result=0
for pid in "${jobs[@]}"; do wait "$pid" || result=1; done
(( result == 0 ))
shapes=()
jewels=()
while read -r id rest; do
    shapes+=("Provider$id.shape")
    jewels+=("Jewel$id.shape")
done < providers
fuses=()
for ((i=0; i+1<${#hostUnits[@]}; i++)); do
    [[ ${hostUnits[i]} =~ ^BoundUnit([0-9]+)\.form$ ]]
    fuses+=("Fuse${BASH_REMATCH[1]}.shape")
done
awk -v launcher=launcher/units -f "$here/Bind.awk" units CheckedKernel.shape InstalledPort.shape Admission.shape Tables.shape \
    Start.shape Dispatch.shape Bare.shape Limit.shape Bytes.shape Chart.shape Trail.shape Fleet.shape Flight.shape Crate.shape Dock.shape Draw.shape Wash.shape Spring.shape Bend.shape Brook.shape Bay.shape Wave.shape Hoist.shape Quartz.shape Jet.shape Routes.shape Kite.shape Jetway.shape Kestrel.shape Keep.shape Bridge.shape \
    Syntax.shape Atlas.shape "${receipts[@]}" Shore.shape Jade.shape Whole.shape \
    Host.shape Launch.shape Lift.shape Crest.shape Origin.shape Landing.shape World.shape \
    March.shape Mast.shape Muse.shape Maple.shape Node.shape Nexus.shape Optic.shape Onset.shape Orbit.shape Pageant.shape Purge.shape Parade.shape \
    Quiver.shape Query.shape Quorum.shape Quest.shape \
    Yonder.shape Yam.shape Yawn.shape Yardstick.shape Yule.shape Yale.shape Yield.shape \
    Zest.shape Zinc.shape Zenith.shape Zen.shape "${shapes[@]}" "${jewels[@]}" "${fuses[@]}" > application
[[ $(wc -l < application) == 3 ]]
printf 'Form: orbitOS walks kernel text and data from physical tables, checks two spill endpoints and locates first refusal or translation change\n'
printf 'Form: paradeOS replays a cold user translation cache, accounts for invalidation and misses, traces first stale use to a last writer\n'
printf 'Form: yieldOS links physical guard calls and receipt gaps, winning writes and cache-independent exclusion intervals\n'
printf 'Form: zenOS relates cached quanta, isolated bills, ledger and last physical owners to launcher RAM\n'
printf 'Form: questOS links coherent data issues, every charged prefix and public cache costs on paired loads\n'
printf 'Form: nexusOS applied to the same pair; interleaved owner traces, switch-byte prices, first refused offer and two-entry reset witness\n'
printf 'Form: mappedOS applied to the same launcher and guest; physical issue and tariff histories through first refusal, unrestricted boot through the argument spill\n'
printf 'Form: joinedOS applied at 38 launcher slabs and %d guest slabs, 166 ticks from successful profile to four-segment load, same RAM at reset, entry and guard history\n' "${#shapes[@]}"
printf 'Form: installedImage applied at %d concrete slabs, %d arguments matched by term\n' "${#shapes[@]}" "$(( 2 * ${#shapes[@]} ))"
printf 'Form: %d userOk CALLs, live argument loads, physical push and caller result on the same %d slabs\n' "$probes" "${#jewels[@]}"
printf 'Form: checked caller continuations through four branch paths or forwarding RET, including CR3 switch\n'
printf 'Form: checked every issue and first changed user byte against same-boot permission history, through first refusal or to any horizon\n'
printf 'Form: decoded entire resident text from RAM, including ports and frame charges, no site map\n'
printf 'Form: installedOS applied at the same slabs; privileged startup through kernelStart, six window providers, pgLimit through both returns, pgBytes mode/size/range paths, all-byte sweep with CR3, pgWalk, both PTE reads and pgFill with pgTakeUser, pgTake, kAlloc and kZero\n'
printf 'Form: seven helper receipts, checked allocator return or reached malformed input, no refill callback\n'
printf 'Form: pgTakeUser and its three high checks, charged recycling and wiping, low fallback and ordinary OOM\n'
printf 'Form: byte RAM after load, every unguarded userOk arrival, first changed text byte or checked ABI split and actual guard outcomes\n'
printf 'Form: first return at every linked userOk continuation and all later subspans on success, current grants or first denial with root, table or frame diagnosis\n'
printf 'Form: unguarded RAM-only entry through first compiled spill, paired least-refusal scan and prefix charges\n'
printf 'Form: %d linked controls (%d calls, %d branches, %d raw calls, %d raw branches)\n' \
    "$(( direct + rawBranches ))" "$calls" "$branches" "$rawCalls" "$rawBranches"
printf 'Form: %d userOk probes, %d callers, %d modules; %d operands, %d decisions, %d forwarded\n' \
    "$probes" "$callers" "$modules" "$operands" "$decisions" "$forwards"
printf 'Form: current RAM decode for all ordinary encodings, guarded history equality and raw-port layout\n'
printf 'Form: resident segments, prefix RAM integrity, access and two-run histories under the checked bus policy\n'
printf 'Form: current RAM walks, resident rights per event and exact bootLeaf handoff after 17 events\n'
printf 'Form: erased execution through bootLeaf; for every budget exact agreement or a first rejected access\n'
printf 'Form: installedTables, byte readback of 1024 leaves and 1534 large entries, no writable executable leaf\n'
printf 'Form: loan protocol including nested shutdown, disjoint RAM frame; trace lifting under simulation\n'
printf 'Form: resident text and both rings after publication on one boot history under decoded suffix grants and raw/IRQ contracts\n'
printf 'Form: loan lifetime, fresh and reused pairs, both rings at every modeled store, %d linked instructions\n' "$sites"
printf 'Form: capability arithmetic, scoped tickets, installed runner text invariant under raw/IRQ frames\n'
printf 'Form: supervisor access proof, %d units at 0x10000c\n' "$(( $(wc -l < units) - 1 ))"
