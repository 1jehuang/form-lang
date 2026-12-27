#!/usr/bin/env bash
# Check and assemble a private snapshot. Only publish the completed link.
set -euo pipefail
[[ $# == 1 ]] || { echo 'usage: grant/build.sh OUTPUT_PATH' >&2; exit 2; }
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(mktemp -d -- "$(dirname -- "$1")/.grant.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cp "$root/form" "$here"/Grant*.form "$work/"
(
    cd "$work"
    mkdir asm
    profile=aadc3893bcb9ed481ece51a04ceb188bfaf02c6b25b7cf7157c8db6d80b50411
    key=828bccf7b82355478260ef72a23b09eddc00c0070ef75bab4b0e5ea8dc71ac1e
    ./form --assembly-set --architecture "2:$profile:$key GrantEntry Grant" GrantEntry.form asm
    as --64 -o entry.o asm/GrantEntry.s
    as --64 -o grant.o asm/Grant.s
    ld -m elf_x86_64 -z noexecstack -o form-grant entry.o grant.o
    cmp form "$root/form"
    for f in Grant*.form; do cmp "$f" "$here/$f"; done
)
mv -fT -- "$work/form-grant" "$1"
