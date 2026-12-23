#!/usr/bin/env bash
# Build a normal, statically admitted FIP group. An operator may replace
# exactly the last stage at build time, never the policy or trusted roots.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
case $# in
    0) out="$here/../../../.lake/serverless" ;;
    1|3) out=$1 ;;
    *) echo 'usage: build.sh [OUT [STAGE_DIR REVIEWED_SHA256]]' >&2; exit 2 ;;
esac
mkdir -p -- "$out"
out=$(cd -- "$out" && pwd)
work=$(mktemp -d "$out/.fip.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/src"
cp "$here"/*.form "$work/src/"
profile=edfb25f9f4c97075d1b3f62a91be3e8345b075b6855b5dfce6bd1cf865456a8b
fail() { echo "FIP: $*" >&2; exit 1; }
(
    cd "$work/src"
    [[ $(sha256sum -- FipProfile.form) == "$profile  FipProfile.form" ]] || fail 'architecture digest mismatch'
)
if (( $# == 3 )); then
    package=$2
    reviewed=$3
    [[ $reviewed =~ ^[[:xdigit:]]{64}$ ]] || fail 'missing stage approval'
    for file in AppStage.form StageProof.form Stage.profile; do
        input="$package/$file"
        [[ -f $input && ! -L $input ]] || fail 'expected regular stage files'
        head -c 65537 -- "$input" >"$work/src/$file"
        [[ $(wc -c <"$work/src/$file") -le 65536 ]] || fail 'stage file too large'
        tr -d '\012\040-\176' <"$work/src/$file" | cmp -s /dev/null - || fail 'non-ASCII stage file'
    done
    (
        cd "$work/src"
        pin=$(sha256sum -- AppStage.form StageProof.form Stage.profile | sha256sum)
        [[ ${pin%% *} == "$reviewed" ]] || fail 'stage digest mismatch'
        # A package cannot supply its own architecture. Require the fixed
        # four-line interface. admit.awk checks every listed gate, no cuts,
        # and the exact confinement proposition with trusted interpretations.
        awk 'NR==1 && /^module AppStage [0-9a-f]+$/ {next}
             NR==2 && /^proc runStage 1 / {next}
             NR==3 && $0=="flow runStage Plan_runStage" {next}
             NR==4 && /^law confined_runStage : / {next}
             {exit 1} END {if (NR!=4) exit 1}' Stage.profile || fail 'invalid stage interface'
        sed '/^module AppStage /,$d' FipProfile.form >base
        cat base Stage.profile >FipProfile.form
    )
    composed=$(sha256sum -- "$work/src/FipProfile.form")
    profile=${composed%% *}
fi
bash "$here/link.sh" "$work" "$profile"
# Reject concurrent edits to the inputs of this publication. No candidate
# (including a reviewed package) runs until after all checks have passed.
for file in "$here"/*.form; do
    name=${file##*/}
    if (( $# == 3 )); then
        case $name in AppStage.form|StageProof.form|FipProfile.form) continue ;; esac
    fi
    cmp -s "$file" "$work/src/$name" || fail "$name changed during build"
done
mv -T -- "$work/form-fip" "$out/form-fip"
printf 'Built Form isolated processes: %s/form-fip\n' "$out"
