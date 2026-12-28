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
    profile=62c108c8fb9d505e70d301979c6e59139d994d7c570ef487dd72e2e6d142f2e1
    key=6e1c6573525446080ccb1819f58a8928e1c365ab8dc70da886fcb7fd71080d21
    ./form --assembly-set --architecture "2:$profile:$key GrantEntry Grant" GrantEntry.form asm
    as --64 -o entry.o asm/GrantEntry.s
    as --64 -o grant.o asm/Grant.s
    ld -m elf_x86_64 -z noexecstack -o form-grant entry.o grant.o
    cmp form "$root/form"
    for f in Grant*.form; do cmp "$f" "$here/$f"; done
)
mv -fT -- "$work/form-grant" "$1"
