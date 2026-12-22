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
    # Independent CLI: ELF. The publisher additionally supplies the exact
    # directory of .s files consumed by the assembler in this build.
    (( $# == 1 || $# == 2 ))
    [[ -f $1 ]]
    candidate=$1
    [[ $candidate == /* ]] || candidate=$PWD/$candidate
    [[ $form == /* ]] || form=$PWD/$form
    units=()
    if (( $# == 2 )); then
      [[ -d $2 ]]
      units+=("$(cd "$2" && pwd)")
    fi
    cd "$work"
    # Frozen v2 closure, not inferred from the candidate or refreshed by
    # the publisher. No source or byte quotation is performed in shell.
    architecture='2:54d2f299fd059e51b3ac49493421e6ab8f2bcb2d9d6cf72223a5debf6c4e1a29 BindArguments BindAssembly BindBacking BindBook BindBudget BindCharge BindClaim BindClosed BindConclude BindConstants BindContext BindCover BindDomain BindEntry BindEquality BindEvaluate BindExports BindExtents BindFence BindFiles BindFinal BindFixed BindFocus BindFoldText BindFrames BindFresh BindGates BindGlobals BindGoal BindGroups BindHead BindHeadings BindImage BindIndexes BindInput BindJobs BindJoin BindLabels BindLayout BindLedger BindLenses BindLibraries BindLiteral BindLoaded BindLoci BindLog BindLower BindMain BindMatch BindMount BindNodes BindPage BindPieces BindPortal BindPorts BindPositions BindProgram BindPublish BindRates BindRebuild BindReceipts BindRedex BindReindex BindRelease BindReplay BindRetain BindReview BindRole BindRoots BindRules BindScopes BindSectors BindSegment BindSequence BindSheet BindShift BindSlice BindSort BindSource BindSpan BindSpell BindSpine BindStatement BindStatic BindSurface BindSyntax BindTape BindText BindTid BindTokens BindTwin BindTyping BindUnified BindVerify BindWitness BindHost'
    compile_binder() {
      local mod=$1
      if ! "$form" --assembly --architecture "$architecture" "$mod.form" "$mod.s" >"$mod.log" 2>&1; then
        echo "machine binder rejected: $mod" >&2
        tail -8 "$mod.log" >&2
        return 1
      fi
      as --64 -o "$mod.o" "$mod.s"
    }
    objects=()
    for mod in ${architecture#* }; do
      compile_binder "$mod" &
      pids+=("$!")
      objects+=("$mod.o")
      if (( ${#pids[@]} == 4 )); then join; fi
    done
    join
    ld --fatal-warnings -z noexecstack -o Binder "${objects[@]}"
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
  if ! "$form" --check "$part" >"$part.log" 2>&1; then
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
