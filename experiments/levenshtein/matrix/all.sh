#!/usr/bin/env bash
# Keep the ranking and every optimization run in a single history session.
set -euo pipefail
[[ $# == 3 ]] || { echo "usage: $0 LANGUAGES_CHECKOUT TOOLS_DIRECTORY CPU" >&2; exit 2; }
root=$(realpath "$1")
tools=$(realpath "$2")
cpu=$3
[[ $cpu =~ ^[0-9]+$ ]] || exit 2
if [[ -n ${LEV_HISTORY:-} ]]; then export LEV_HISTORY="$(realpath -m "$LEV_HISTORY")"; fi
cd "$(dirname "$0")"
export LEV_PARENT_RUN=$(python3 -c 'import uuid; print(uuid.uuid4().hex)')
export LEV_NOTE="${LEV_NOTE:-Complete leaderboard with all mask and batch runs}"
input="$root/levenshtein/levenshtein-words.txt"
echo "History session: $LEV_PARENT_RUN" >&2
gapdir=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/lev-gap.XXXXXXXX")
trap 'rm -rf -- "$gapdir"' EXIT
LEV_GAP_REPORT="$gapdir/report.md" ./compare.py "$root" "$tools" "$cpu" >&2
taskset -c "$cpu" ../run.sh "$input" --batches >&2
taskset -c "$cpu" uv run --script ../search.py "$input" >&2
python3 leaderboard.py "$LEV_PARENT_RUN"
printf '\n'
cat "$gapdir/report.md"
comparison=$(python3 -c 'import uuid; print(uuid.uuid4().hex)')
echo "Paired control: $comparison" >&2
LEV_PARENT_RUN="$comparison" taskset -c "$cpu" ../run.sh "$input" --corridor >&2
python3 archive_race.py "$LEV_PARENT_RUN" --comparison "$comparison"
