#!/usr/bin/env bash
# Validate the actual linked file. Never execute the candidate. The normal
# publisher has already checked the compiler pin. See docs/RESIDENT.md for
# the assumptions on input quotation and the machine algebra.
set -euo pipefail
export LC_ALL=C
q=$(cd "$(dirname "$0")" && pwd)
src=${q%/*}
form=$1
[[ $form == /* ]] || form=$PWD/$form
kind=$2
shift 2
work=$(mktemp -d "${TMPDIR:-/tmp}/form-bytes.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf -- "$work"' EXIT
cp "$q"/*.form "$work/"

join() {
  local p fail=0
  for p in "${pids[@]}"; do wait "$p" || fail=1; done
  pids=()
  return "$fail"
}
pids=()

# Plain --check can replay a local success report. Use only the private
# cache of this quotation, never an entry from the caller's directory.
proof_run() (
  cd "$work" && "$form" "$@"
)

# The frame proposes a chart, not a proof. The verified compilation must
# link the chart back to @payload and @image and reproduce the same rows.
vector_quote() {
  local -a extra=()
  local format=rows
  if [[ $kind == program ]]; then
    format=form
    extra=(-v bridge="$work" -f "$q/MixedBridge.awk")
  fi
  cp "$1" "$work/Sample.form"
  cat >> "$work/Sample.form" <<'FORM'

def mvSample : (forall (B : Type2) (L : Type3),
    (B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L) := @payload
FORM
  "$form" --proof-frame "$work/Sample.form" "$work/frame" > "$work/frame.log"
  od -An -tu8 -v "$work/frame" | awk -f "$q/MixedBytes.awk" > "$work/bytes"
  "$form" --kind "$format" "$1" "$work/rows" > "$work/rows.log"
  od -An -tu1 -v "$work/rows" > "$work/wire"
  awk -v out="$work" -f "$q/ScalarRows.awk" -f "$q/RvDigits.awk" -f "$q/RvInput.awk" \
    -f "$q/MixedQuote.awk" "${extra[@]}" "$work/wire" "$work/bytes"
}

object_quote() {
  local -a extra=()
  if [[ $kind == program ]]; then
    extra=(-v bridge="$work" -f "$q/ObjectBridge.awk" -f "$q/ProgramRows.awk" -f "$q/ObjectRows.awk")
  fi
  od -An -tu1 -v -- "$1" > "$work/wire"
  od -An -tu1 -v -- "$2" > "$work/elf"
  awk -v symbol="$3" -v arena="$4" -v returns="$5" -v placement="${6-}" \
    -f "$q/QuoteNumbers.awk" -f "$q/ScalarRows.awk" -f "$q/ObjectHomes.awk" -f "$q/ObjectFile.awk" \
    -f "$q/ObjectQuote.awk" "${extra[@]}" "$work/wire" "$work/elf" > "$work/Leaf.form"
}

rv_template() {
  local digest
  template=$(awk '$1==997 {print $2}' "$src/../../bootstrap/host.txt")
  digest=$(printf '%s\n' "$template" | sha256sum)
  [[ ${digest%% *} == 3ffc944ef8c812a5bfec8043bbf13f69c0abe6d803615052ba455d41f92a7c3f ]] || {
    echo 'RV input: wrong host entry resource' >&2; exit 1;
  }
}

rv_quote() (
  local -a extra=()
  if [[ $kind == program ]]; then
    extra=(-v bridge="$1" -f "$q/ProgramRows.awk" -f "$q/RvBridge.awk")
  fi
  cd "$1"
  awk -v out=. -v template="$template" -f "$q/ScalarRows.awk" \
    -f "$q/RvDigits.awk" -f "$q/RvEnvelope.awk" -f "$q/RvInput.awk" -f "$q/RvQuote.awk" \
    "${extra[@]}" wire elf > intervals
)

# The ordered roots must be the ones checked by this build, not a list
# supplied by the candidate or inferred from its exported symbols.
case $kind in
  program)
    # Import Program first, including the compiler-authenticated semantics
    # prefix. Keep the specification and implementation in the same file.
    library=$q/../../../FormLang
    modules=(BinNat BinNatLeaf BoundBranch BoundLoop BoundMemory BoundVector BulkCopyNat
      Equality ImageFold IsaCost IsaResource IsaResourceOrder NatArithLeaf NatDivMod
      NatIntLeaf NatLin Native Program ProgramBase ProgramBatch ProgramBound
      ProgramBoundLaws ProgramBranch ProgramBudget ProgramCharge ProgramChargeLaws
      ProgramChargeScalar ProgramChargeVector ProgramImage ProgramLeaf ProgramMemory
      ProgramResult ProgramScalar ProgramSum ProgramTight ProgramTotal ProgramUntilComplete
      ProgramUntilSound ProgramVector ProgramVisits ProgramWalk ProgramWalkLaws TsoBase
      TsoLogic X64Isa)
    for mod in "${modules[@]}"; do
      [[ ! -e $work/$mod.form ]]
      cp "$library/$mod.form" "$work/"
    done
    snapshot=$(cd "$work" && sha256sum -- "${modules[@]/%/.form}" | sha256sum)
    [[ ${snapshot%% *} == 36940ca1c32cd51e75075af1c9f1ea46705f56f67ef8a728de6b3fdcad227e88 ]] || {
      echo 'machine proof: unexpected program library or source' >&2; exit 1;
    }
    admit() {
      local markers=$1 marker
      shift
      if ! proof_run "$@" > "$work/admit.log" 2>&1; then
        echo "machine proof rejected: $markers" >&2
        tail -6 "$work/admit.log" >&2
        return 1
      fi
      for marker in $markers; do
        grep -Fxq "checked $marker by term" "$work/admit.log" || {
          echo "incomplete program proof: $marker" >&2; return 1;
        }
      done
    }

    # The parser still authenticates Program and checks the literal theorem.
    # This selector supplies a fixed contract kind and two identifiers.
    contract() {
      awk '
        NR == 1 && $0 == "import Program" {kind="Satisfies"}
        NR == 1 && $0 == "import ProgramResult" {kind="Returns"}
        NR == 1 && $0 ~ /^import Program(Bound|BoundLaws|Budget)$/ {kind="Within"}
        NR > 1 && $1 == "import" {bad=1}
        $1 == "theorem" && $3 == ":" && ($4 == "Satisfies" || $4 == "Returns" || $4 == "Within") && $6 == "@image" && $7 == ":=" {
          if ($4 != kind) bad=1
          n++; spec=$5; proof=$2
        }
        END {
          if (bad || n != 1 || spec !~ /^[a-zA-Z_][a-zA-Z_0-9]*$/ || proof !~ /^[a-zA-Z_][a-zA-Z_0-9]*$/) exit 1
          print kind,spec,proof
        }' "$1"
    }
    with_contract() {
      local mod
      head -n 1 "$program"
      if [[ $predicate == Within ]]; then echo 'import ProgramTight'; fi
      for mod; do echo "import $mod"; done
      tail -n+2 "$program"
      # The machine theorems need Satisfies. For a ceiling, recover the
      # bill of this very walk, not the limit (which can have slack).
      if [[ $predicate == Within ]]; then
        printf '\ndef selectedSpec : ProgSpec := prTight %s @image\n' "$spec"
        printf 'theorem selectedCorrect : Satisfies selectedSpec @image := prTightExact %s @image %s\n' "$spec" "$proof"
        printf 'theorem selectedBelow (s : ProgState) : prBelow (prBill (selectedSpec s)) (prBill (%s s)) := prTightBound %s @image %s s\n' "$spec" "$spec" "$proof"
        return
      fi
      if [[ $predicate == Returns ]]; then
        printf '\ndef selectedSpec : ProgSpec := prDerived %s @image\n' "$spec"
      else
        printf '\ndef selectedSpec : ProgSpec := %s\n' "$spec"
      fi
      printf 'theorem selectedCorrect : Satisfies selectedSpec @image := %s\n' "$proof"
    }
    # One private graph per compilation. Never reuse a generated chart,
    # a compiled file or an admission log from another target or placement.
    certify() (
      local price=$1 target=$2 input=$3 parent=$work
      shift 3
      local work program pair predicate spec proof required root homes
      [[ -f $input ]]
      work=$(mktemp -d "$parent/proof.XXXXXXXX")
      cp "$parent"/*.form "$work/"
      program=$work/Subject.form
      cp -- "$input" "$program"
      pair=$(contract "$program") || {
        echo 'program input: expected import Program and one literal Satisfies theorem, import ProgramResult with Returns, or import ProgramBound, ProgramBoundLaws or ProgramBudget with Within' >&2; exit 1;
      }
      read -r predicate spec proof <<<"$pair"
      required="$proof selectedCorrect"
      if [[ $predicate == Within ]]; then required+=" prTightExact prTightBound selectedBelow"; fi
      root=$work/Admitted.form
      case $target in
        rv64)
          (( $# == 0 ))
          admit "$proof" --kind form "$program" "$work/rows"
          admit "$proof" --kind elf "$program" "$work/input.elf"
          od -An -tu1 -v "$work/rows" > "$work/wire"
          od -An -tu1 -v "$work/input.elf" > "$work/elf"
          rv_template
          rv_quote "$work"
          {
            with_contract ProgramRVLeaf
            cat "$work/rv-sites.part" "$work/ProgramRVTransfer.form"
          } > "$root"
          admit "$required rpTransfer prRVSingle prRVSource prRVPrice rlGround rlHead0 rlTable rlRows rlBytes rlPrice rlTransfer rlCertified" \
            --kind elf "$root" "$work/verified.elf"
          cmp -- "$work/input.elf" "$work/verified.elf"
          ;;
        object)
          (( $# == 3 || $# == 4 ))
          [[ $1 =~ ^[A-Za-z_][A-Za-z_0-9]*$ && $2 =~ ^([0-9]+|0x[0-9A-Fa-f]+)$ ]]
          [[ $3 =~ ^(void|[0-9]+(,[0-9]+)?)$ ]]
          local -a args=(--object "$1")
          if [[ $2 != 0 ]]; then args+=(--base "$2"); fi
          if [[ $3 != void ]]; then args+=(--return "$3"); fi
          homes=${4-}
          if (( $# == 4 )); then
            [[ $homes == stack || $homes =~ ^[0-9]+:[a-z0-9]+(,[0-9]+:[a-z0-9]+)*$ ]]
            args+=(--homes "$homes")
          fi
          admit "$proof" --kind form "$program" "$work/rows"
          admit "$proof" "${args[@]}" "$program" "$work/input.o"
          object_quote "$work/rows" "$work/input.o" "$1" "$2" "$3" "$homes"
          # Split at SysHistory to fit the checker arena. Both roots import
          # the very same Leaf and generated table from this quotation.
          {
            with_contract ProgramSysVLeaf
            cat "$work/object-sites.part" "$work/ProgramSysVLeafHistory.form"
          } > "$root"
          admit "$required objectVirtual objectLinked sysTransfer leafWire leafSite0 leafTable leafProgram leafClosed leafRows leafHistory" \
            "${args[@]}" "$root" "$work/verified.o"
          cmp -- "$work/input.o" "$work/verified.o"
          admit 'objectVirtual objectLinked leafTable leafBilled sysPhysical vbCall vBill leafPhysical' --check "$work/ProgramSysVLeafBill.form"
          if [[ -n $price ]]; then
            admit "objectVirtual objectLinked leaf${price}Cost" --check "$work/Program${price}Cost.form"
          fi
          ;;
        rvv)
          (( $# == 0 ))
          vector_quote "$program"
          {
            with_contract ProgramMixed ProgramMixedScalar MixedCells MixedParts
            cat "$work/Vector.form" "$work/mixed-sites.part"
          } > "$root"
          admit "$required pmMove pmFlip pmBroadcast pmBinary pmLoad pmStore pmLiteral pmAdd pmSub pmFence pmReadWord pmWriteWord pmFold pmSource pmPriced leafRuns leafRows leafBytes leafPriced" \
            --kind form "$root" "$work/verified"
          cmp -- "$work/rows" "$work/verified"
          ;;
        *) echo 'program input: expected rv64, object or rvv' >&2; exit 2 ;;
      esac
      cmp -- "$input" "$program"
    )
    if (( $# )); then
      # This is a check of a user-supplied contract, not kernel publication.
      # The publisher always checks the fixed, reviewed set below.
      (( $# >= 2 ))
      certify '' "$@"
      echo "Form: checked costed @image transfer to $1"
      exit 0
    fi
    (
      certify '' rv64 "$work/ProgramSum.form"
      certify '' rv64 "$work/ProgramBranch.form"
      certify '' rv64 "$work/ProgramMemory.form"
      certify '' rv64 "$work/BoundLoop.form"
      certify '' rv64 "$work/BoundBranch.form"
    ) & pids+=("$!")
    (
      certify '' object "$work/ProgramSum.form" leaf 0 2
      certify '' object "$work/ProgramBranch.form" leaf 0 1
      certify '' object "$work/ProgramMemory.form" leaf 0 0
      certify '' object "$work/BoundMemory.form" leaf 0 2
    ) & pids+=("$!")
    (
      # The very same source at both placements; also prove whole-text bills.
      certify Direct object "$work/ProgramLeaf.form" leaf 0 6 6:rax,7:r10
      certify Stack object "$work/ProgramLeaf.form" leaf 0 6 stack
    ) & pids+=("$!")
    (
      certify '' rvv "$work/ProgramBatch.form"
      certify '' rvv "$work/ProgramWindow.form"
      certify '' rvv "$work/BoundVector.form"
    ) & pids+=("$!")
    join
    for mod in "${modules[@]}"; do cmp -- "$library/$mod.form" "$work/$mod.form"; done
    echo 'Form: checked costed @image transfer to RV64, SysV and mixed RV64'
    exit 0
    ;;
  rvv)
    # --kind elf deliberately refuses vector code. Prove the actual
    # @image and @payload together in a verified *compact* compilation.
    (( $# == 0 ))
    program=$work/VectorBatch.form
    vector_quote "$program"
    {
      echo 'import MixedCells'
      echo 'import MixedParts'
      echo 'import MixedPriceConfig'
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

theorem compilerPriced : MPImage certN (mvRows @image) (mvBytes @payload) :=
  mpVerified certN (mvRows @image) (mvBytes @payload) compilerVerified
FORM
    } > "$work/Admitted.form"
    if ! "$form" --kind rows "$work/Admitted.form" "$work/verified" > "$work/verified.log" 2>&1; then
      echo 'machine proof rejected: mixed RV64' >&2
      tail -5 "$work/verified.log" >&2
      exit 1
    fi
    for marker in exact_batch mvPairs mvSafeStore mvConfigure mvEnter mvBadConfig mvAllowed mvDenied \
        mvMeaning mvCover mvFollow mvExecute mvRun mvLink mvFinish vectorLinked vectorVerified \
        compactRows emittedBytes compilerVerified mpMV mpFold mpRun mpVerified mpConfigFour compilerPriced; do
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
    rv_template
    rv_check() {
      local file="$batch/$1.form" marker
      shift
      if ! proof_run --check "$file" > "$file.log" 2>&1; then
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
      rv_quote "$batch"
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
    rv_check RvPrice rpWidth rpTransfer rpExecute rvPriceChecked &
    pids+=("$!")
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
    placement=
    if [[ ${1-} == --homes ]]; then
      # Do not let awk -v reinterpret an escape in the requested ABI.
      [[ -n ${2-} && $2 != *\\* ]] || { echo 'object input: invalid placement' >&2; exit 1; }
      placement=$2
      shift 2
    fi
    (( $# && $# % 5 == 0 ))
    reports=()
    while (( $# )); do
      [[ -f $1 && -f $2 && $3 =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]]
      [[ $4 =~ ^([0-9]+|0x[0-9A-Fa-f]+)$ && $5 =~ ^(void|[0-9]+(,[0-9]+)?)$ ]]
      object_quote "$1" "$2" "$3" "$4" "$5" "$placement"
      if ! proof_run --check "$work/Leaf.form" > "$work/leaf.log" 2>&1 ||
         ! grep -Fxq 'checked objectLinked by term' "$work/leaf.log" ||
         ! grep -Fxq 'checked objectVirtual by term' "$work/leaf.log"; then
        echo 'machine proof rejected: scalar object' >&2
        tail -5 "$work/leaf.log" >&2
        exit 1
      fi
      reports+=("Form: checked scalar object $3, $(($(wc -c < "$1") / 32)) rows")
      shift 5
    done
    if ! proof_run --check "$work/VirtualBill.form" > "$work/sysv.log" 2>&1; then
      echo 'machine proof rejected: scalar object' >&2
      tail -5 "$work/sysv.log" >&2
      exit 1
    fi
    for marker in vLinked vpCompose vpCall vPrice obDecode obPhysical obPrefix vbCall vBill; do
      grep -Fxq "checked $marker by term" "$work/sysv.log" || {
        echo "incomplete object proof: $marker" >&2; exit 1;
      }
    done
    printf '%s\n' "${reports[@]}"
    exit 0
    ;;
  kernel)
    # Independent CLI: ELF. The publisher additionally supplies the exact
    # directory of .s files consumed by the assembler in this build.
    (( $# == 1 || $# == 2 ))
    [[ -f $1 ]]
    candidate=$1
    [[ $candidate == /* ]] || candidate=$PWD/$candidate
    units=()
    if (( $# == 2 )); then
      [[ -d $2 ]]
      units+=("$(cd "$2" && pwd)")
    fi
    cd "$work"
    # Frozen v2 closure, not inferred from the candidate or refreshed by
    # the publisher. No source or byte quotation is performed in shell.
    architecture='2:2ceeb36069c9a0067b0a7c16346de3a7a12a525ee540fcf669943eef715bdc85:0ae87cac7483ae9a0b699457223ffa7701f32a65da62adebb7e461e1865396f3 BindArguments BindAssembly BindBacking BindBook BindBudget BindCharge BindClaim BindClosed BindConclude BindConstants BindContext BindCover BindDomain BindEntry BindEquality BindEvaluate BindExports BindExtents BindFence BindFiles BindFinal BindFixed BindFocus BindFoldText BindFrames BindFresh BindGates BindGlobals BindGoal BindGroups BindHead BindHeadings BindImage BindIndexes BindInput BindJobs BindJoin BindLabels BindLayout BindLedger BindLenses BindLibraries BindLiteral BindLoaded BindLoci BindLog BindLower BindMain BindMatch BindMount BindNodes BindPage BindPieces BindPortal BindPorts BindPositions BindProgram BindPublish BindRates BindRebuild BindReceipts BindRedex BindReindex BindRelease BindReplay BindRetain BindReview BindRole BindRoots BindRules BindScopes BindSectors BindSegment BindSequence BindSheet BindShift BindSlice BindSort BindSource BindSpan BindSpell BindSpine BindStatement BindStatic BindSurface BindSyntax BindTape BindText BindTid BindTokens BindTwin BindTyping BindUnified BindVerify BindWitness BindHost'
    # Use a single authenticated snapshot rather than 96 full replays.
    if ! "$form" --assembly-set --architecture "$architecture" BindArguments.form . >binder.log; then
      tail -8 binder.log >&2
      exit 1
    fi
    sed -n '/^target=x86-64-system /,$p' binder.log > Binder.work
    objects=()
    for mod in ${architecture#* }; do
      as --64 -o "$mod.o" "$mod.s"
      objects+=("$mod.o")
    done
    ld --fatal-warnings -z noexecstack -o Binder "${objects[@]}"
    # Require the Binder's own assembly, byte and work evidence before
    # it may contribute to validating another executable.
    bash "$src/check-model.sh" Binder Binder.work
    # Binder retains and rechecks the generated modules. Also compare
    # the library *actually imported* with the reviewed source tree,
    # not just its copy before the proof jobs started.
    ./Binder "$form" "$src" "$candidate" "${units[@]}" > report || {
      cat report >&2; exit 1;
    }
    for source in "$q"/*.form; do
      cmp -s -- "$source" "${source##*/}" || {
        echo "machine library changed while checking: ${source##*/}" >&2; exit 1;
      }
    done
    cat report
    exit 0
    ;;
  port) [[ $# == 1 ]]; src=$src/..; set -- "$1" PortCode ;;
  linux) (( $# && $# % 2 == 0 )) ;;
  *) exit 2 ;;
esac

# Linux executables still use the independent ELF64 adapter. No symbol,
# pathname, comment or arbitrary text is copied into a proposition.
while (( $# )); do
  file=$1
  [[ -f $file && $2 =~ ^[A-Za-z0-9_]+(,[A-Za-z0-9_]+)*$ ]]
  roots=${2//,/ }
  shift 2
  od -An -v -tx1 -- "$file" >"$work/bytes"
  nm -n -- "$file" >"$work/symbols"
  awk -v dump="$work/bytes" -v names="$work/symbols" -v dir="$src" \
      -v roots="$roots" -v artifact="$file" \
      -f "$q/QuoteNumbers.awk" -f "$q/QuoteSource.awk" -f "$q/QuoteElf.awk" \
      -f "$q/QuoteGlobals.awk" -f "$q/QuoteRows.awk" -f "$q/QuoteImage.awk" >"$work/unit"
  [[ -s $work/unit ]]
  cat "$work/unit" >>"$work/claims"
done

awk -v dir="$work" '
  {
    if ($0 !~ /^theorem Bound[0-9]+ : DReady / || length($0)>110000) exit 1
    $2="Bound" NR
    if (!out || bytes + length($0) > 117000) {
      if (out) close(out)
      if (!group || parts>=3) {
        if (group) close(group)
        group=sprintf("%s/Bundle%04d.form",dir,++groups); parts=0
      }
      name=sprintf("Proof%04d",++files); parts++
      print "import " name > group
      out=dir "/" name ".form"
      print "import MachineRows" > out
      bytes=0
    }
    print > out
    bytes+=length($0)+1
  }
  END {if (!NR) exit 1; print NR}
' "$work/claims" >"$work/expected"

prove() {
  local part=$1
  if ! proof_run --check "$part" >"$part.log" 2>&1; then
    echo 'machine proof rejected:' >&2
    tail -6 "$part.log" >&2
    return 1
  fi
}
for part in "$work"/Bundle*.form; do
  prove "$part" &
  pids+=("$!")
  if (( ${#pids[@]} == 4 )); then join; fi
done
join
awk -v n="$(cat "$work/expected")" '
  $1=="checked" && $2~/^Bound[0-9]+$/ {
    count++
    if ($2!="Bound" count || $3!="by" || $4!="term") bad=1
  }
  END {
    if (bad || !n || count!=n) {
      print "incomplete machine evidence" > "/dev/stderr"; exit 1
    }
    print "Form: checked " count " linked machine propositions"
  }
' "$work"/Bundle*.form.log
