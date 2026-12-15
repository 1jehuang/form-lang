#!/usr/bin/env bash
# Maintainer packaging only. The resulting kit runs with an empty PATH.
set -euo pipefail
export LC_ALL=C
umask 022
if (( $# != 1 )) || [[ $1 == -* || -z $1 ]]; then
    echo 'usage: scripts/package-form.sh NEW-ARCHIVE.tar.gz' >&2
    exit 2
fi
out=$1
if [[ -e $out || -L $out ]]; then
    echo "refusing to replace $out" >&2
    exit 1
fi
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
commit=$(git -C "$repo" rev-parse --verify 'HEAD^{commit}')
stamp=$(git -C "$repo" show -s --format=%ct "$commit")
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-dist.XXXXXXXX")
archive=''
trap 'rm -rf -- "$work"; if [[ -n $archive ]]; then rm -f -- "$archive"; fi' EXIT
kit=form-linux-x86_64
mkdir "$work/$kit"
# Read one immutable tree. Never ship local drafts, caches or reference tools.
git -C "$repo" -c tar.umask=0022 archive --format=tar "$commit" -- form LICENSE docs/FORM-KIT.md \
    ':(glob)FormLang/*.form' ':(glob)examples/*.form' ':(glob)bootstrap/*.form' \
    ':(glob)bootstrap/*.sha256' bootstrap/{host.txt,native.elf,seed.elf} \
    config/runtime-policies.json | tar -xf - -C "$work/$kit"
(
    cd "$work/$kit"
    mv docs/FORM-KIT.md README.md
    rmdir docs
    printf '%s\n' "$commit" > REVISION
)
archive=$(mktemp -- "$(dirname -- "$out")/.form-kit.XXXXXXXX")
tar -C "$work" --format=ustar --sort=name --mtime="@$stamp" --owner=0 --group=0 \
    --numeric-owner -cf - "$kit" | gzip -n > "$archive"
# Test the archive itself, not the checkout used to produce it.
mkdir "$work/test"
tar -xzf "$archive" -C "$work/test"
(
    cd "$work/test/$kit"
    PATH='' ./form --bootstrap ../out
    PATH='' ../out/form3 --audit
    PATH='' ../out/form3 --check examples/mixed.form
)
# Link a complete archive into place only if the destination is still free.
chmod 644 "$archive"
ln -T -- "$archive" "$out"
printf 'Form development kit from %s\n' "$commit"
sha256sum -- "$out"
