#!/usr/bin/env bash
# Compose one new installation against the already published kernel. The
# checkout and its original form-os are trusted; packages supply data only.
set -euo pipefail
export LC_ALL=C
fail() { echo "Form OS: $*" >&2; exit 1; }
if (( $# < 4 || $# > 13 || ($# - 1) % 3 != 0 )); then
    echo 'usage: install.sh NEW_DIRECTORY SLOT=NAME PACKAGE REVIEWED_SHA256 [...]' >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
base=$here/../../../.lake/serverless
out=$1
shift
[[ -n $out && $out != */ && ! -e $out && ! -L $out ]] || fail 'expected a new directory'
parent=$(cd -- "$(dirname -- "$out")" && pwd -P)
stage=$(mktemp -d -- "$parent/.install.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
# Check the actual copied inputs. A concurrent publisher cannot silently
# pair one launcher with a different supervisor, work report or group.
files=(form-kernel form-kernel.host.work form-kernel.host.model form-kernel.elf form-kernel.work form-kernel.model form-fip form-fip.work form-fip.model form-os)
for f in "${files[@]}"; do
    [[ -f $base/$f && ! -L $base/$f ]] || fail 'run scripts/kernel/build.sh form-kernel first'
    cp -- "$base/$f" "$stage/"
done
# The staged copy is portable; it must not let us silently re-label an
# old kernel as built from the installer's current checkout.
receipt=$("$base/form-os" check)
[[ $receipt =~ 'Build inputs: '([a-f0-9]{64})' (checkout matched)' ]] || fail 'rebuild the canonical kernel'
sources=${BASH_REMATCH[1]}
copy=$("$stage/form-os" check)
[[ $copy == *"Build inputs: $sources "* ]] || fail 'mixed kernel publications'
bash "$here/build.sh" --os "$sources" "$stage" "$@"
"$stage/form-os" check
# Publish an entire verified set under a new name, never replace a prior one.
mv -nT -- "$stage" "$out"
[[ ! -d $stage ]] || fail 'target already exists'
trap - EXIT
printf 'Installed Form OS: %s/form-os\n' "$out"
