#!/usr/bin/env bash
# Validate the actual linked file. Never execute the candidate. The normal
# publisher has already checked the compiler pin. See docs/RESIDENT.md for
# the assumptions on input quotation and the machine algebra.
set -euo pipefail
export LC_ALL=C
q=$(cd "$(dirname "$0")" && pwd)
src=${q%/*}
form=$1
kind=$2
shift 2
work=$(mktemp -d "${TMPDIR:-/tmp}/form-bytes.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cp "$q"/*.form "$work/"

join() {
  local p fail=0
  for p in "${pids[@]}"; do wait "$p" || fail=1; done
  pids=()
  return "$fail"
}
pids=()

# The ordered roots must be the ones checked by this build, not a list
# supplied by the candidate or inferred from its exported symbols.
case $kind in
  rvv)
    # --kind elf deliberately refuses vector code. Prove the actual
    # @image and @payload together in a verified *compact* compilation.
    # Use the frame only for guessing a chart. The final two transport
    # theorems would fail even for a coherent change to both proposals.
    (( $# == 0 ))
    program=$work/VectorBatch.form
    cp "$program" "$work/Sample.form"
    cat >> "$work/Sample.form" <<'FORM'

def mvSample : (forall (B : Type2) (L : Type3),
    (B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L) := @payload
FORM
    "$form" --proof-frame "$work/Sample.form" "$work/frame" > "$work/frame.log"
    od -An -tu8 -v "$work/frame" | awk -f "$q/MixedBytes.awk" > "$work/bytes"
    "$form" --kind form "$program" "$work/rows" > "$work/rows.log"
    od -An -tu1 -v "$work/rows" > "$work/wire"
    awk -v out="$work" -f "$q/ScalarRows.awk" -f "$q/RvDigits.awk" -f "$q/RvInput.awk" \
      -f "$q/MixedQuote.awk" "$work/wire" "$work/bytes"
    {
      echo 'import MixedCells'
      echo 'import MixedParts'
      cat "$program" "$work/Vector.form"
      cat <<'FORM'
theorem vectorVerified : MVVerified certN wire0 payload :=
  fun (Z : Prop) (seal : MVPairs -> MVSafeStore ->
      forall (P : Prop), P -> (P -> MVImage certN wire0 payload) -> Z) =>
    seal mvPairs mvSafeStore MVLinkLaw mvLink vectorLinked

theorem compactRows (P : XTape -> Prop) (h : P wire0) : P (mvRows @image) := h
theorem emittedBytes (P : XTape -> Prop) (h : P payload) : P (mvBytes @payload) := h

theorem compilerVerified : MVVerified certN (mvRows @image) (mvBytes @payload) :=
  emittedBytes (MVVerified certN (mvRows @image))
    (compactRows (fun (w : XTape) => MVVerified certN w payload) vectorVerified)
FORM
    } > "$work/Admitted.form"
    if ! "$form" --kind form "$work/Admitted.form" "$work/verified" > "$work/verified.log" 2>&1; then
      echo 'machine proof rejected: mixed RV64' >&2
      tail -5 "$work/verified.log" >&2
      exit 1
    fi
    for marker in exact_batch mvPairs mvSafeStore mvConfigure mvEnter mvBadConfig mvAllowed mvDenied \
        mvMeaning mvCover mvFollow mvExecute mvRun mvLink mvFinish vectorLinked vectorVerified \
        compactRows emittedBytes compilerVerified; do
      grep -Fxq "checked $marker by term" "$work/verified.log" || {
        echo "incomplete RVV proof: $marker" >&2; exit 1;
      }
    done
    cmp -s "$work/rows" "$work/verified" || { echo 'RVV: changed compact output' >&2; exit 1; }
    rows=$(awk '{n+=NF} END{print n/32}' "$work/wire")
    echo "Form: checked mixed RV64, $rows rows, $(wc -l < "$work/bytes") payload bytes"
    exit 0
    ;;
  rv64)
    (( $# && $# % 2 == 0 ))
    template=$(awk '$1==997 {print $2}' "$src/../../bootstrap/host.txt")
    digest=$(printf '%s\n' "$template" | sha256sum)
    [[ ${digest%% *} == 3ffc944ef8c812a5bfec8043bbf13f69c0abe6d803615052ba455d41f92a7c3f ]] || {
      echo 'RV input: wrong host entry resource' >&2; exit 1;
    }
    rv_check() {
      local file="$batch/$1.form" marker
      shift
      if ! "$form" --check "$file" > "$file.log" 2>&1; then
        echo 'machine proof rejected: scalar RV64' >&2
        tail -5 "$file.log" >&2
        return 1
      fi
      for marker; do
        if ! grep -Fxq "checked $marker by term" "$file.log"; then
          echo "incomplete RV64 proof: $marker" >&2
          return 1
        fi
      done
    }
    # Every leaf gets an empty proof directory. Nothing is reported
    # until every argument to the reset theorem has been admitted.
    reports=()
    while (( $# )); do
      [[ -f $1 && -f $2 ]]
      batch="$work/image$#"
      mkdir "$batch"
      cp "$work"/*.form "$batch/"
      od -An -tu1 -v -- "$1" > "$batch/wire"
      od -An -tu1 -v -- "$2" > "$batch/elf"
      (cd "$batch" && awk -v out=. -v template="$template" -f "$q/ScalarRows.awk" \
        -f "$q/RvDigits.awk" -f "$q/RvEnvelope.awk" -f "$q/RvInput.awk" -f "$q/RvQuote.awk" wire elf > intervals)
      rows=$(awk '{n+=NF} END{print n/32}' "$batch/wire")
      names=(rvLocal rvProgress rvReady rvLink rvChecked rvConnect rvClose rbJoin
               rbTrapOffset rbPayloadOffset headerLinked entryLinked monitorLinked
               payloadLinked payloadStarted payloadReported)
      if [[ -s $batch/intervals ]]; then
        # The range proofs use identical definitions of the file-wide
        # label map. Require every argument of the checked linker, in
        # order, including ranges that are not reachable at runtime.
        awk -v n="$rows" 'NF!=2 || $1!=cursor+0 || $2<=$1 || $2>n {exit 1}
          {cursor=$2} END {if(cursor!=n) exit 1}' "$batch/intervals"
        rv_check Payload "${names[@]}"
        while read -r start end; do
          rv_check "Range$start" "range${start}to$end" &
          pids+=("$!")
          if (( ${#pids[@]} == 4 )); then join; fi
        done < "$batch/intervals"
        join
      else
        rv_check Payload "${names[@]}" "range0to$rows"
      fi
      reports+=("Form: checked scalar RV64, $rows rows")
      shift 2
    done
    # Reset and monitor are identical across the batch. Check once,
    # in parallel, against the same snapshot. mtChecked produces the
    # exact MTChecked used by mtVerify; neither takes a target path.
    batch=$work
    rv_check RvFromReset rbSetup rbWipeAll rbHandoffChecked rbStartup rbBlankRead \
      rbFollow rbCold rbBridge rbFromReset &
    pids+=("$!")
    rv_check MonitorExecution mtSequence mtInput mtOutput mtDrain mtFill mtDigits \
      mtComplete mtJump mtYes mtNo mtNumerals mtAccept mtReject mtSupply mtRun \
      mtDeliver mtImageFinite mtExecution MTChecked mtChecked &
    pids+=("$!")
    rv_check MonitorFile mtProtect mtInstalled mtAllWords mtCodeLive mtSucceeded \
      mtFinish mtEcall mtBoot mtAssemble mtClose MTChecked mtVerify &
    pids+=("$!")
    join
    printf '%s\n' "${reports[@]}"
    exit 0
    ;;
  object)
    # Check every literal VProduct, then its universal elimination once.
    # Both roots import the same definitions from this private snapshot.
    (( $# && $# % 5 == 0 ))
    reports=()
    while (( $# )); do
      [[ -f $1 && -f $2 && $3 =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]]
      [[ $4 =~ ^([0-9]+|0x[0-9A-Fa-f]+)$ && $5 =~ ^(void|[0-9]+(,[0-9]+)?)$ ]]
      od -An -tu1 -v -- "$1" > "$work/wire"
      od -An -tu1 -v -- "$2" > "$work/elf"
      awk -v symbol="$3" -v arena="$4" -v returns="$5" \
        -f "$q/QuoteNumbers.awk" -f "$q/ScalarRows.awk" -f "$q/ObjectHomes.awk" -f "$q/ObjectFile.awk" \
        -f "$q/ObjectQuote.awk" "$work/wire" "$work/elf" > "$work/Leaf.form"
      if ! "$form" --check "$work/Leaf.form" > "$work/leaf.log" 2>&1 ||
         ! grep -Fxq 'checked objectLinked by term' "$work/leaf.log" ||
         ! grep -Fxq 'checked objectVirtual by term' "$work/leaf.log"; then
        echo 'machine proof rejected: scalar object' >&2
        tail -5 "$work/leaf.log" >&2
        exit 1
      fi
      reports+=("Form: checked scalar object $3, $(($(wc -c < "$1") / 32)) rows")
      shift 5
    done
    if ! "$form" --check "$work/VirtualLinked.form" > "$work/sysv.log" 2>&1 ||
       ! grep -Fxq 'checked vLinked by term' "$work/sysv.log"; then
      echo 'machine proof rejected: scalar object' >&2
      tail -5 "$work/sysv.log" >&2
      exit 1
    fi
    printf '%s\n' "${reports[@]}"
    exit 0
    ;;
  kernel)
    [[ $# == 1 ]]
    kernel=1
    digest=$(sha256sum "$src/Architecture.form")
    roots=$(awk '$1=="module"{print $2}' "$src/Architecture.form" | paste -sd ' ')
    inventory=$(awk -F'"' '/^string modules /{print $2}' "$src/Build.form")
    [[ $inventory == "2:${digest%% *} $roots" && -n $roots ]] || {
      echo 'machine input: supervisor inventory or architecture pin mismatch' >&2; exit 1;
    }
    set -- "$1" "${roots// /,}"
    ;;
  port) kernel=0; [[ $# == 1 ]]; src=$src/..; set -- "$1" PortCode ;;
  linux) kernel=0; (( $# && $# % 2 == 0 )) ;;
  *) exit 2 ;;
esac

# Inputs to the proof checker are closed: no symbol spelling, file path,
# comment, string, or other arbitrary token is copied into a proposition.
images=$(($# / 2))
: > "$work/budgets"
: > "$work/changes"
unitNo=0
while (( $# )); do
  file=$1
  [[ -f $file && $2 =~ ^[A-Za-z0-9_]+(,[A-Za-z0-9_]+)*$ ]]
  roots=${2//,/ }
  shift 2
  od -An -v -tx1 -- "$file" >"$work/bytes"
  nm -n -- "$file" >"$work/symbols"
  ((++unitNo))
  awk -v changes="$work/changes" -v unitNo="$unitNo" -v dump="$work/bytes" -v names="$work/symbols" -v dir="$src" \
      -v rates="$work/Rates.form" -v budgets="$work/budgets" -v catalog="$work/catalog" \
      -v mounted="$work/Mounted.form" -v tid="$work/Taken.form" -v route="$work/Routed.form" \
      -v pages="$work/Paged.form" -v sizes="$work/Measured.form" -v visit="$work/Visited.form" -v exits="$work/Returned.form" \
      -v positioned="$work/Positioned.form" -v begun="$work/Begun.form" \
      -v kernel="$kernel" -v launch="$work/Launched.form" -v head="$work/Brought.form" -v roots="$roots" -v artifact="$file" \
      -f "$q/QuoteNumbers.awk" -f "$q/QuoteSource.awk" -f "$q/QuoteElf.awk" \
      -f "$q/QuoteGlobals.awk" -f "$q/QuoteEntry.awk" -f "$q/QuoteNative.awk" -f "$q/QuoteDescriptor.awk" \
      -f "$q/QuoteReloc.awk" -f "$q/QuoteRows.awk" -f "$q/QuoteHead.awk" -f "$q/QuoteStack.awk" \
      -f "$q/QuotePages.awk" -f "$q/QuoteVisit.awk" -f "$q/QuoteReturn.awk" \
      -f "$q/QuoteTid.awk" -f "$q/QuoteImage.awk" >"$work/unit"
  [[ -s $work/unit ]]
  cat "$work/unit" >>"$work/claims"
done

# Recompute coverage from the quoted operations, independently of the
# stack solver. Group priced rows so only they need the closed rate table.
priced=0
set -- "$work/claims"
: > "$work/nodes"
if (( kernel )); then
  priced=$(awk -v dir="$work" -f "$q/StackPair.awk" "$src/Architecture.form" \
      "$work/Rates.form" "$work/budgets" "$work/claims")
  set -- "$work/priced" "$work/plain"
fi

# Reuse the very same indexed leaf for pricing and dispatch. Split below
# host limits and generate a typed consumer for the fragments of each ELF.
awk -v dir="$work" -v kernel="$kernel" -v bound="$priced" -f "$q/Gather.awk" "$@" >"$work/expected"
awk -v steps="$work/Stepped.form" -v kernel="$kernel" -v selected="$work/selected" -f "$q/GatherFiles.awk" "$work/sheets" >"$work/Delivered.form"
awk -f "$q/RelImage.awk" "$work/sheets" >"$work/Rebased.form"
if (( kernel )); then
  # Read the same ELF, claims and charged/plain partition. All cut
  # indices, including the complete RX extent, are checked again below.
  (cd "$work" && awk -f "$q/QuoteElf.awk" -f "$q/QuoteNative.awk" -f "$q/QuoteRows.awk" \
      -f "$q/QuoteHeader.awk" -f "$q/QuoteLoads.awk" -f "$q/QuoteInstall.awk" budgets sheets claims)
fi

prove() {
  local part=$1
  if ! "$form" --check "$part" >"$part.log" 2>&1; then
    echo 'machine proof rejected:' >&2
    tail -6 "$part.log" >&2
    return 1
  fi
}
# Requiring the precise exported theorem names also rejects a deleted
# import or an empty but syntactically valid module. Independent roots
# bound the native parser's peak size; every root is mandatory.
closure() {
  local root=$1 name
  shift
  prove "$work/$root.form" || return 1
  for name; do
    if ! grep -Fxq "checked $name by term" "$work/$root.form.log"; then
      echo "incomplete machine evidence: $root.$name" >&2
      return 1
    fi
  done
}
# Form 0.4.0 cannot admit the entire expanded trap and return proofs in one module.
# Force the exact type of each argument of QCertified and YCertified in Form. Merely
# reusing a theorem name at a weaker type does not discharge it.
bound_law() {
  local root=$1 type=$2 name=$3
  shift 3
  printf 'import %s\n\ntheorem bound%s : %s := %s\n' \
    "$root" "$root" "$type" "$name" >"$work/Bind$root.form" || return 1
  closure "Bind$root" "$name" "bound$root" "$@"
}
# Require the exact provider types consumed by nRoll, not just the
# existence of a final theorem in each separately checked family.
# One check for both existing page claims and the shared concrete page.
# Keep the old module receipt alongside its stronger co-instantiation.
joint_law() {
  local family=$1 root=$2 type=$3 name=$4 jt=$5
  shift 5
  printf 'import Joint%s\n\ntheorem bound%s : %s := %s\ntheorem boundJoint%s : %s := jvInit%s\n' \
    "$family" "$root" "$type" "$name" "$family" "$jt" "$family" >"$work/Bind$root.form" || return 1
  closure "Bind$root" "$name" "bound$root" "jvInit$family" "boundJoint$family" "$@"
}
native_laws() {
  local family
  for family; do
    bound_law "Shelf$family" "NInit$family" "nInit$family" || return 1
  done
}
if (( kernel )); then
  startup=(elfBootSite elfBootCall elfBootReturn elfBootTarget)
  # A single receipt applies both ELF-derived profiles, including every
  # untaken arm. The four proof inputs to JPaging are mandatory too.
  closure Measured page{1..52} issued{Limit,Init,Index,Flags,Fix,Take,Return} issued \
    dist{1..52} measured{Limit,Init,Index,Flags,Fix,Take,Return} measured jReceipt installedPages &&
  # Installed reset-to-CPU consumer. A similarly named weaker result is
  # not enough. Match the producer below at the same Positioned indices.
  bound_law Begun "CLaunched ${startup[*]} -> MWLinked ${startup[*]}" installedRun \
      mwFirst mwJoin mwLayout mwSeparate roLift mwCover mwRestrict mwSole mwAtSetup mwActual mwAperture \
      mwPhoto mwThen mwVerified "${startup[@]}" &
  pids+=("$!")
  # Fail early on a changed entrypoint or message, alongside the first
  # row batches. The other six proofs supplying HFinal are mandatory too.
  closure Brought cExtend cClose hComplete hSeal hVerified hClaims hRanges hLock \
      run{1..16} step{1..20} started handedStart verifiedStart iChart walkedEntry wiredPorts &
  pids+=("$!")
  closure Returned exit{Resume,Enter,Tests,Start,Handler,Clear,Pop,Slow,Fatal,Halt} \
      yAppend yDistance returnBytes yVerified installedReturns &&
    closure StackExecution zOpen zNoOver zUniform zPay zBegin zVisitPay zEntryOpen zFirst zExtend \
      zPaid zRegion zInside zService zEntryOk zLocalOk zPushOk zCalls zEnters zRestore \
      zFetch zHandover zDescend zSave zHold zBook zBookLive zActivate zMemory zRetire &
  pids+=("$!")
  # Two file-derived profiles and four checked arguments discharge
  # TLinked. Bind each argument at its exact type before publication.
  closure Routed op{1..55} span{1..55} whole{5,20,28,52} base{5,20,28,52} \
      symbolsRead selected extents tSelector tReads tKeep tConserve tSystem tReceipt installedTid &&
    closure Visited trap{0..38} qBranch trapTarget trapVectors trapEntry qVerified installedTraps \
      wArrival wStart wDoor installedCall &
  pids+=("$!")
  join
  # This application consumes the finite extents quoted from this file.
  # Run after the narrower receipts so they keep their own diagnostics.
  closure Mounted seen{Paging,Mode,Vectors,Saves,Router,Validation,Restore,Strings,Output,Registers,Random} \
      nExpose nBounds installedNative finiteNative nMount nInspect nInFile nExactLayout \
      nProcess nLaunch nStarted installedBoard nRecord installedHardware
fi
# Require the two directions of the table correspondence and the loading
# proof even for an image with a single fragment. The kernel consumer
# further uses the board from Mounted, dRun and nFull at their exact types.
release=()
if (( kernel )); then release=(gExec gLaunch gBuild gAutomatic gReleased iTip iLeft iRight iActual iFile entryOpened); fi
closure Delivered gForward gBackward gComplete gJoin gPin gReadTape gReadScript gConsistent gPhoto gProgram "${release[@]}"
# Require instruction-state and tape refinement for all files, not just
# the kernel: each Stepped theorem consumes the very same ordered cuts.
closure Stepped ixDecode ixBurst ixFirst ixPair ixMove ixPass ixJoin ixNext ixBody ixBlock \
    ixPush ixDevice ixRun ixFull ixPure ixMachine ixReady ixSource ixProgram frBoard
# Specialize the exact IXProgram result without unfolding every opcode
# and the 144-way kernel script in the same 0.4.0 conversion budget.
bound_law FreshFile '(forall (batch : GScript), IXProgram batch -> IXComplete batch)' \
    frProgram frFull frBoard frLink frLinked frDecode frJoin frFirst frWalk frTrim frCharge frExpose frStores
# Carry the original script across any number of guarded packet visits.
# The two closed rules and their same-table application are separate
# checked cuts; neither entry may be supplied by the ELF or the caller.
bound_law StreamAll STRules stRules stPrepend stVisit stScalar stPacket stHardware stEvents stHead stFail \
    stRun stAdvance stRoll stErasure stSplice
bound_law StreamUse STApply stApply stRelease stDispatch stInstall stWindow stFinishPath stCertified
# The 0.4 checker has a bounded expansion budget. Require the actual
# RARelease proof at the type consumed by every paired file application.
bound_law RelFile RARelease raRelease raCertified raResolve raPath raExecute raFetch raVisit raChange raTransfer fExecute
closure Rebased raJoin RARelease RAFile
bundles=("$work"/Bundle*.form)
if (( kernel )); then
  bundles+=("$work"/Sector*.form "$work"/Sort*.form "$work"/{Backing,Segment,Sequence}.form)
fi
for part in "${bundles[@]}"; do
  prove "$part" &
  pids+=("$!")
  if (( ${#pids[@]} == 4 )); then join; fi
done
join
if (( kernel )); then
  # Require the file-level segment consumer at the literal split and
  # end PC. Backing imports the disjoint slabs and their projection tree.
  closure Installed boundLabel rxLabel rxSeries rxMore rxUntouched rxRepeat rxWritten \
      rxGlue rxUnroll rxRoll rxIssued rxPacked rxSetup rxForward rxPlace rxStart \
      iConnect rxLink rxRelease installedImage
  # PreparedAt and installedFile meet at the same range constants.
  # The independent seal checks all of the bytes and indices as well
  # as the typed receipts. No approval from a previous build is used.
  closure Loaded ldHeaderCopied ldConstantsCopied ldSeedCopied ldData prepared preparedAt
  # Label compares both complete strings with the byte-indexed load.
  # The three actual-PC applications and their typed providers are split
  # over the same proof queues below, not folded into one huge module.
  closure Label lbLabels seenText
  # Guarded consumes the very same RXBundle. Check its SALink provider,
  # its universal permission argument and its entry-service refinement at
  # their exact types in the four work queues below.
  # Reuse the exact paid file. The other cut instantiates the pointwise
  # proof at kgDecode, kmDecode, NAvailable and the original ODProfile.
  printf '%s\n' \
    'import Paid' \
    'import HarborFile' \
    'theorem harborImage : HBPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC := hbPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC paidImage' >"$work/Harbored.form"
  printf '%s\n' \
    'import HarborDirect' \
    '' \
    'theorem boundHarborDirect (exact : HBExact) (lift : HBLift) : HBChoice HBUse := exact HBUse (hbDirect lift)' >"$work/BindHarborDirect.form"
  # Expensive, independent static theorems share the same concurrency
  # ceiling as the row bundles. All jobs are joined before acceptance.
  # verifiedStart consumes the exact witness types produced by the six
  # independently budgeted frames below. Never accept just the row count.
  # A projected postcondition cannot justify unprojected execution.
  # In the same four queues, require the six concrete banks that can
  # hide registers, the exact board, and the granted-operation rule.
  # The installed deck and closed traversal specialize the exact same
  # IXComplete script at byte RAM; all three proofs are mandatory.
  native_laws Paging Saves Router &&
    bound_law HarborSigned 'HBSigned' hbSigned fpStatus hbStatus &&
    bound_law HarborGrant 'HBDeck' hbDeck JVLayout NAvailable &&
    bound_law HarborLocked '(JVBundle JVStart -> JVBundle HBReady)' hbLocked hbReady hbMemory hbWindow hbFinite &&
    bound_law VoyageLaw '(STAppend -> VOLaw PAExecute VOPersist)' voLaw voFull voFixed voBegin voJoin voProceed voExtend voAnswer voSecure &&
    bound_law PatrolUse PAApply paApply paDispatch paRelease bmWorld stInstall &&
    bound_law UprightBankRegisters URInitRegisters urInitRegisters \
        urSetGS urSetFS urGetGS urGetFS urInvalidate urSaveFP urLoadFP urFlush urClock urFault urRoot urSwitch &&
    # These cuts share Assembled/Organized with the exact service slots.
    closure Origins wdSeal wdResolve wdView wdTable wdTrack originMap wardedImage &&
    closure Guarded saBefore saRelease segmentBelow guardedImage &&
    bound_law FootRates 'FPRates' fpRates fpIdle fpPlaces fpRoot fpCall fpChild fpPay &&
    bound_law MeterStart '(SMStart smWatch)' smStart smOne smCaller smEnter smCall smReturn smLeaf smFlat smStop \
      smMotion smStep smInspect smHere smLater smFinal smForget smStable smAddress smPassed smFailed smResult &&
    bound_law OutletPair ODBoth odBoth odPoint odGrant odPermit odSelect odPrinted odHLeaf odHalted &&
    closure Outcome lbOutput lbLayout lbFinish lbAt atImage &&
    bound_law MirrorFull '(MRDerive mrScope)' mrReady mrAnalyze mrCompare mrClose mrAdvance mrFull mrDerive mrSeen &&
    bound_law FootTogether 'FPFlight' fpFlight fpFly fpBegin fpInstall fpSend fpFinish &&
    bound_law LitPackage '((MWSeparate -> ROLift -> ROAdd -> GReadTape -> RXUnroll -> LBProof) -> forall (sites : NLayout), LBOutputs sites -> LBPackage hpStart sites)' lbPackage mwSeparate roLift roAddLeft gReadTape rxUnroll lbPack &&
    closure Complete ldRelease installedFile &&
    bound_law Launched "CLaunched ${startup[*]}" broughtUp "${startup[@]}" \
      cLoaded cWhole cEndGate cMountAll cFromMultiboot cLaunch &&
    bound_law HeadMap 'HMap' hRoute hWalkDistance hToFetch hLeaPlace hOrdinary hMap &&
    bound_law HeadAssemble 'HCompiled' hCompiled hRunTurn hRunLast hRepeat hRunPuts hMain hReject hProcedures &&
    closure PageSolver jOriginal jSelect jMachineProof jFrameLaw jFrames jLaunch jBranches \
      jPrime jLocate jVerify jTurn jPick jMasked jRound jBottom jLoop jBody jPerform jSolve jSolver &&
    # Check the producer and exact consumer of DScans in separate native budgets.
    # Scan from any regular frontier. Also require the exact history law
    # consumed by the installed CALL continuation in Begun.
    bound_law DriveRun DScans dRun dfCarry dfCount dfAccumulator dFeeds dSearch dResolve eEmpty eStop \
      aScan aOffers aSelected dPrefix &&
    bound_law ByteCertified BMFact bmFact bmReads bmAllSizes bmTransport bmBack1 bmBack2 bmBack4 bmBack8 &&
    bound_law ByteBanned BMNoPort bmNoPort &&
    bound_law ExtendBoost EBoost eBoost eAppend eRestart eCarry eOrigin lSource fExecute dContinue \
      aQuestions aAnswer aMore aSummary aOpening aContinuing &&
    # Apply the laws to the physical run and recover the earlier positive
    # result under its device condition in the same checked context.
    bound_law MirrorPromote '(forall (scope : MRScope), MRDerive scope -> MRLift (MRKernel scope))' mrLift &&
    bound_law FootAdmit 'FPAdmit' fpAdmit &&
    bound_law InPaths IPaths iPaths iFlight iEnter iExtend iApply iAdmit iStart iBanner iShow iPuts \
      iSent iAddressed iStatus iStackOpen &&
    bound_law AskRestore ARestore aRestore aRecover &&
    bound_law VisitStorage QStorageProof qStorage qEdge21 qPosition qPush qSaves qInspect qAt22 qSystemProof qInterruptProof &&
    bound_law VisitProof QSolution qRunWith qStoresOrigin qMaskedOrigin qHWOrigin qSysOrigin qHold qReport qDeliver &&
    bound_law TidInstall TInstall tInstall jLift jUse tUse &&
    bound_law ReturnHalt YStopLaw yStopLaw kmFatalReady hServiceHalt yPanic &
  pids+=("$!")
  # Convert the *same* table and startup receipt to the byte machine.
  # The exact continuation is checked in a separate Form budget below.
  native_laws Vectors Events &&
    bound_law JointAssemble '(NRoll -> JVBoard)' jvBoard jvNormal jvReal urRoll &&
    bound_law HarborExact 'HBExact' hbExact HBPanel ODProfile &&
    bound_law HarborLift 'HBLift' hbLift HBPass HBProfile &&
    bound_law VoyagePromote 'VOPromote' voPromote VOPersist PAExecute voWith &&
    bound_law WardRelease WDLink wdLink wdRelease wdTurn paApply &&
    bound_law PatrolLinked PAProofs paAll paResolve paPick paClean paBoth paChoice urEquipment paMove paRun &&
    joint_law Mode UprightBankMode URInitMode urInitMode 'JVInitMode' \
        urFatal urMatch urWhole urSame urMake urBind &&
    joint_law Output UprightBankOutput URInitOutput urInitOutput 'JVInitOutput' \
        urPutByte urBurst urDebug urHalt urStop urSleep &&
    bound_law UprightEquipment URBus urEquipment \
        urHardware urBus urCanon urFull urGranted urRead &&
    closure Landed lbUpgrade lbPlaced reachedImage &&
    closure Powered odUpgrade odQuiet odPlaced poweredImage &&
    closure Metered smPlaced meteredImage &&
    closure Charged fpBook chargedEntry &&
    closure Paid fpPlaced paidImage &&
    closure Harbored hbUpgrade hbPlaced paidImage harborImage &&
    bound_law TickKernel '(forall (subject : MRSubject), MRLift subject -> MRLift (ixSubject subject))' ixKernel ixLift ixImage ixReadBoth ixPure ixFull &&
    closure Mirrored mrPlaced observedImage &&
    bound_law OutletStart ODStart odStart &&
    bound_law LitSupply '(MWSeparate -> ROLift -> ROAdd -> GReadTape -> RXUnroll -> LBProof)' lbSupplied lbConstants lbCode lbRows lbPick lbStrings lbAlign lbLead lbPlaces lbProof &&
    bound_law LockProof ROProof roProof ldZero ldExtent ldCasePair ldPoint ldLower ldSeparate ldEnclose \
      ldMerge ldTape ldPiece ldNext ldInsert ldPre ldInitial roDecide roAddLeft roFind roWindow \
      roBlock roUnion roTaller roCeiling &&
    bound_law LoadLink '(ROProof -> LDLink)' ldLink ldStart ldUpgrade roFixed roTrack &&
    bound_law SpanGuards SAGuards saGuards saOrigins saTables saBudget saHead saTail saSaved saInner \
      saFixed saFields saPermit saMove saStride saSolve saInside saLeaf saPage saGate \
      ctPoint ctPermit ctIndex ctChain ctForward ctBackward ctDiagonal ctRank \
      ctLast ctAdvance ctFirst ctTrans ctBreak ctBuild &&
    bound_law ByteReal BMTranslate bmTranslate bmDispatch bmInstall bmSpecialize bmPorts \
      bmWorld bmLaw bmOld bmBX bmFlags bmOutRam bmUpSetup bmUpGate &&
    bound_law NativePresent NOffer nOffer nPack nRoll &&
    closure KernelRun kBootChecked kServiceChecked kFixedChecked keSysReady keIrqReady \
    kInstalled kExecute kReset kRunning kFromBoot &&
    closure DriveCases dClaim dClaimCall dLeaf dJoin dCarry dCount dAccumulator dFound dAbsent &&
    closure DriveKernel dChecked dLimit dFiniteBlock dFiniteRow dFeeds dSearch dStep dPrefix \
      dQuiet dFetch dHit dResolve dRun dContinue dKernel &&
    bound_law HeadResult '(HLaunch -> HProgram)' hProgram hObservePorts hPoint hFromWords hWriteSlots hRealize hPreparedCaller hProgress &&
    bound_law InPositive '(IPaths -> IReplace bmExecute iExecute)' iPositive iPrepare iExecute &&
    closure UserStable uTables uUnchanged uContinue uReplay uSnapshot uStable uImmutable &&
    closure PageRunner jPin jReadSame jIdentify jFuture jActive jRestrict jFree jRunner &&
    bound_law VisitResults QResults qResults qOutSys qOutError qOutSimple &&
    bound_law TidExecution TExecution tExecution \
      tDo{Start,Vector,Dispatch,Index,Select,Lookup,Identity,Task,Load,Answer,Complete,Reload,Refuse,Store,Signal,Leave} &&
    bound_law ReturnGates YGateProof yGateProof yLift yIssue yGateLaw \
      kvReadyEnter kvReadyResume kpPopReady kpIretReady &
  pids+=("$!")
  (
    native_laws Mode Strings Random Output &&
    joint_law Random UprightBankRandom URInitRandom urInitRandom 'JVInitRandom' \
        urFeature urWord urTry urBad urWall urHave urByte urOK &&
    bound_law HarborUpgrade 'HBUpgrade' hbUpgrade HBChange HBRoute HBRun &&
    bound_law HarborSail 'HBSail' hbSail HBFire hbStatus &&
    bound_law VoyageApply 'VOExact' voExact voSelect wdTurn paApply &&
    bound_law WardInstall WDInstall wdInstall wdAdapt paInstall urMount nBounds &&
    bound_law UprightBoard URDeploy urDeploy \
        urRoll urMount urFree urCombine &&
    bound_law FootAfter 'FPFollow' fpAfter fpFollow fpAccept fpReject fpAppend &&
    bound_law OutletPrepare ODPlan odPlan nOffer nInitOutput odRoots &&
    closure Spoken lbFrames lbFrameIO lbSystem lbMessage lbVoice lbSpoken atBoot &&
    bound_law MirrorLink 'MRLink' mrJoin fpStatus mrStatus &&
    bound_law JointLink '(forall (claim : NLayout -> WDSetup -> Prop), (JVBundle JVStart -> JVBundle claim) -> JVCase claim)' jvLink jvLoad jvImage jvStart jvMount jvPlant jvExact jvBundle &&
    bound_law VoyageServe 'VOServe' voServe WDPhysical PAExecute voWith &&
    bound_law FootCheck '(FPRates -> FPAdmit -> FPFlight -> FPFollow -> forall (site code ret start : XTape), FPBook site code ret start -> FPRepeat fpCost start)' fpRepeat fpCost smMotion smCaller &&
    bound_law LitInitialize '(LBTools -> BMFact -> LBStart)' lbInitialize lbStart &&
    bound_law SpanLink '(SAGuards -> SALink)' saLink saWalk saAdjacent saFit saUpper saClear \
        saStart saUpgrade saSlice saAdvance saThread saRise &&
    closure TrapMasks rTrapMasksChecked eventFrameIrqFrame popFrameIret &&
    closure ServiceMasks rServiceMasksChecked randomFramewallRead RegisterFramekSaveFP &&
    closure LimitFull cEntryFixed cEntryPC cEntryRead cContinue cFollow cKernel \
        lSingle lCollect lWord lRefuse lDecides lMove lSource lResult lKernel lSafe lFull lUnblocked &&
    closure RawProofs vstVector32 tsSnapshot tsWhole tvExactResume tvExactbootIret rngetEntropy &&
    closure UserSystem uDecide uExpose uGrant uDest uCommitted uExact uImage uServe uInterval \
        uEpoch uArrival uNoDoor uCodes uAdmit uReach uExtend uCR3 uCR2 uPageFault uDelivered uAccess uSystem &&
    closure PageLimitRun jShortLaw jLimitStart jLimitEnd jCalculate jResolve jRejects jInterval jLimitRun &&
    # Connect the multi-step witness to the very same installed byte machine.
    bound_law InConnect IConnect iConnect iImprove bmWorld mwSeparate &&
    bound_law AutoFull '(DScans -> NTraversal)' nFull dTraversal nLeaf nJoin nChecked nSearch \
        nRequest nExternal nValid nPlans nProject nNextProof nLocate nNo nYes nAdmit nChoose nKernel &&
    bound_law VisitControl QControlProof qControl qPlain qTimer qSignal qSnapshot qLearn qDispatch &&
    bound_law TidEngine '(TExecution -> TServe)' tServe tWriteLive tASCII tSubtract tRules \
      tGuarded tRelocate tSequence tLinkRead tAct tCall2 tBranch tSat tReport &&
    bound_law VisitCatalog QVCheck qVectors qIndex qRebase qIssue qTable &&
    # installedCall, installedTid and installedReturns supply the three
    # components of WTrip, all from this image and the same snapshot.
    bound_law RoundTrip WTrip wTrip wReadAny wCarry wArguments wAfter wTransit wLegal \
      wSanitized wRegisters wAt wDeliver wExit wJoin wConnect
  ) &
  pids+=("$!")
  (
    joint_law Registers ShelfRegisters NInitRegisters nInitRegisters '(URInitRegisters -> JVInitRegisters)' &&
    native_laws Validation Restore &&
    bound_law PatrolInstall PAInstall paInstall paNotice paOverlay nExactLayout nInFile nInspect nChecked &&
    joint_law Strings UprightBankStrings URInitStrings urInitStrings 'JVInitStrings' \
        urPaid urFill urSetWords urZero urCopy urPrefix urPrefixPositive urVacant &&
    joint_law Validation UprightBankValidation URInitValidation urInitValidation 'JVInitValidation' \
        urResume urEnter &&
    bound_law LitTools 'LBTools' lbTools lbNumeric lbReal lbRestored lbCompare lbFlag lbDynamic &&
    bound_law FootLift 'FPLift' fpLift &&
    bound_law MeterLift SMLift smLift &&
    bound_law HarborFeed 'HBFeed' hbFeed voServe FPKernel &&
    bound_law HarborChart 'HBChart' hbChart hbSelect hbPass saLow rxConcat rxSeries hbExtent hbTapes &&
    closure BindHarborDirect hbDirect boundHarborDirect &&
    bound_law VoyageLift '(forall (scope : MRScope), MRDerive scope -> forall (permit : VOPermit) (story : VOStory), VOLaw permit story -> MRLift (voWith permit (VOKernel scope story)))' voLift VOKernel FPThrough IFrom &&
    bound_law FootLink FPLink fpJoin fpStatus smStatus &&
    bound_law MeterLink '(SMLift -> SMJoin odStatus smStatus)' smJoin &&
    bound_law OutletEngine '(ODEngine lbExecute odStatus)' odEngine &&
    bound_law OutletObserve ODObserve odObserve odSystem odAccept odTerminal odCard odReflect &&
    bound_law LitDispatch 'LBContinue' lbDispatch lbEntry lbContinue lbExecute &&
    bound_law SpanService '(forall (rows : FSheet) (start : XTape), SAChange (iExecute rows start) (saExecute rows start))' \
        saChange saRip saExecute &&
    bound_law InFinal '(forall (pc code ret start : XTape), MWLinked pc code ret start -> ILaunch bmExecute pc code ret start)' iFinal &&
    bound_law ByteService '(BMTranslate -> BMClosed bmExecute)' bmRuntime bmExecute MWDelivered EKernel &&
    closure FrameCold rSetupMasksChecked fEffect rEffect fTransferPath fPhysical fExecute fFromBoot &&
    closure GateLaws fspSaveLayout kvlErrorSave kvlNoErrorSave nelHandoff kfFrame KMExecute \
      kArrived kAborted kPhysicalAppend kSourceAppend kUnbounded kReflect &&
    bound_law HeadLaunch '(HMap -> HCompiled -> HLaunch)' hLaunch hToString hServicePrint hServiceHalt hRules &&
    bound_law HeadKernel '(HProgram -> HFile)' hKernel hBridge hAdvance hAttach &&
    closure PageFinal jMap jLift jUse jFour jService jWalkFile jShort jLimitFile jFinal &&
    bound_law VisitEntrance QEntryProof qEntry qLift qEvent qSysReady qSyscall qRaiseOne qRaiseTwo &&
    bound_law VisitRouter QRCheck qRouted qBare qDirect qMatchCall qIssue &&
    bound_law TidPhysical '(TInstall -> TPhysical)' tPhysical tZip &&
    bound_law ReturnTotal YEngine yTotal yEngine yCheck yTestCS yScanRule yFailed yCommit \
      yEnter yResume yFields ySameRead ySafe yExitKeep yPair yMatch yFast ySlow yFinishLaw
  ) &
  pids+=("$!")
  join
fi
# Replay the original row subjects and every file boundary, independently
# of the tree builder. Check the logs from every mandatory proof root.
awk -v n="$(cat "$work/expected")" -v cost="$priced" -v kernel="$kernel" -v images="$images" \
    -v root="$work" -v fixes="$work/changes" -f "$q/GatherSeal.awk" -f "$q/RelSeal.awk" \
    -f "$q/QuoteElf.awk" -f "$q/QuoteRows.awk" -f "$q/LoadSeal.awk" -f "$q/InstallSeal.awk" \
    "$work/catalog" "$work/budgets" "$work/claims" \
    "$work"/Proof*.form "$work"/Bundle*.form "$work/Delivered.form" "$work/Stepped.form" "$work/Rebased.form" "$work/nodes" \
    "$work"/Bundle*.form.log "$work/Delivered.form.log" "$work/Stepped.form.log" "$work/Rebased.form.log"
