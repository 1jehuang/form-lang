#!/bin/sh
# Compatibility adapter for callers requesting exactly HEAD. Git-free use:
# ./form --snapshot LIST
# ./form --package LIST NEW_ARCHIVE
set -eu
if [ "$#" != 1 ] || [ -z "$1" ]; then
    echo 'usage: scripts/package-form.sh NEW-ARCHIVE.tar.gz' >&2
    exit 2
fi
case $1 in
    -*) echo 'expected a new archive path' >&2; exit 2 ;;
    /*) out=$1 ;;
    *) out=$PWD/$1 ;;
esac
if [ -e "$out" ] || [ -L "$out" ]; then
    echo 'expected a new archive path' >&2
    exit 1
fi
repo=$(cd "$(dirname "$0")/.." && pwd)
commit=$(git -C "$repo" rev-parse --verify 'HEAD^{commit}')
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-dist.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf -- "$work"' EXIT
# Read the selected committed blobs directly, never the user's index or
# working files. No checkout filters or archive generator in this path.
mkdir -p "$work/tree/bootstrap/zero" "$work/tree/FormLang" "$work/tree/examples" \
    "$work/tree/config" "$work/tree/docs"
git -C "$repo" ls-tree --name-only -r "$commit" -- form LICENSE docs/FORM-KIT.md \
    docs/FORM-COLD.md docs/FORM-MONITOR.md docs/FORM-BARE.md FormLang examples bootstrap \
    config/runtime-policies.json > "$work/files"
while IFS= read -r path; do
    case $path in
        bootstrap/zero/birth.form|bootstrap/zero/monitor.S|bootstrap/zero/monitor.hex|bootstrap/zero/virt.S|bootstrap/zero/virt.hex) ;;
        */*/*) continue ;;
        form|LICENSE|docs/*|FormLang/*.form|examples/*.form|bootstrap/*.form|bootstrap/*.sha256|bootstrap/host.txt|config/runtime-policies.json) ;;
        *) continue ;;
    esac
    git -C "$repo" cat-file blob "$commit:$path" > "$work/tree/$path"
done < "$work/files"
chmod 700 "$work/tree/form"
(
    cd "$work/tree"
    PATH='' ./form --snapshot ../reviewed
    PATH='' ./form --package ../reviewed "$out"
)
printf 'Form development kit from %s\n' "$commit"
sha256sum -- "$out"
