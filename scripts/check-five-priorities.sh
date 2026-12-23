#!/usr/bin/env bash
# Run the five priority development gates without claiming milestone completion.
# Logs are retained, including on failure. Gates are sequential to avoid racing Lake.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ ${1:-} == -* ]]; then
    echo 'usage: check-five-priorities.sh [report-parent-directory]' >&2
    exit 2
fi
parent=${1:-${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}}
mkdir -p -- "$parent"
report=$(mktemp -d "$parent/five-priorities.XXXXXXXX")
if [[ -z ${HERD7:-} && -x $HOME/.opam/herd/bin/herd7 ]]; then
    export HERD7=$HOME/.opam/herd/bin/herd7
fi
if [[ -z ${VERUS:-} && -x $HOME/.local/share/verus/verus-x86-linux/verus ]]; then
    export VERUS=$HOME/.local/share/verus/verus-x86-linux/verus
fi
snapshot() {
    git rev-parse HEAD
    git status --porcelain=v1 --untracked-files=all
    # Hash the working files, not just HEAD: other agents may have local edits.
    git ls-files --cached --others --exclude-standard -z |
        while IFS= read -r -d '' path; do
            if [[ -f $path ]]; then sha256sum -- "$path"; fi
        done
}
snapshot > "$report/start.txt"
printf 'Gate\tStatus\tLog\n' > "$report/results.tsv"
failed=0
run_gate() {
    local name=$1
    shift
    printf '\nRunning %s: ' "$name"
    printf '%q ' "$@"
    printf '\n'
    local status=0
    "$@" > "$report/$name.log" 2>&1 || status=$?
    printf '%s\t%s\t%s\n' "$name" "$status" "$name.log" >> "$report/results.tsv"
    if (( status )); then
        failed=1
        tail -n 25 "$report/$name.log" >&2
    fi
    printf '%s exited %s\n' "$name" "$status"
}
run_gate build lake build FormLang
run_gate m5 bash -c 'lake env lean scripts/Interleave.lean && lake env lean scripts/ArchitectureProgress.lean && lake env lean scripts/BootProgress.lean && lake env lean scripts/BootExecution.lean && lake env lean scripts/BootNativeExecution.lean'
run_gate m6 bash -c 'lake env lean --run scripts/Synthesis.lean && scripts/formboot/test.sh'
run_gate m4 bash -c 'scripts/check-m4-production.sh && lake env lean scripts/TsoPrefix.lean && lake env lean scripts/TsoControl.lean && lake env lean scripts/X64TsoControl.lean'
run_gate m2 bash -c 'scripts/form-kernel.sh && scripts/check-boot-refinement.sh "$1/boot"' _ "$report"
run_gate m1 bash -c '
    set -e
    python3 scripts/test-cold-sources.py
    python3 scripts/test-cold-virt.py --controls
    python3 scripts/check-lean-free.py
    python3 scripts/check-lean-frozen.py
    python3 scripts/check-linux-rows.py
    python3 scripts/test-linux-rows.py
    python3 scripts/check-linux-pin.py --host ./form bootstrap/linux.form
    python3 scripts/test-linux-pin.py
    python3 -B scripts/test-work.py
    python3 -B scripts/kernel/test_work.py
    scripts/bootstrap.sh --check-reference "$1/bootstrap"
    scripts/check-native-compiler.sh "$1/native"
' _ "$report"
snapshot > "$report/end.txt"
if ! cmp -s "$report/start.txt" "$report/end.txt"; then
    printf '\nWARNING: checkout changed during validation. Results do not certify a single revision.\n' >&2
    # A mixed-revision run must not look like a validated commit to a caller.
    # Preserve an earlier gate failure rather than obscuring it with this code.
    if (( failed == 0 )); then failed=3; fi
fi
cat "$report/results.tsv"
printf '\nReport: %s\n' "$report"
printf 'These are development gates, not completion of the original five milestones.\n'
exit "$failed"
