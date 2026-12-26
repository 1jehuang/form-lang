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
    profile=7dc69d3ba4c58d9ba3bf18aa5c1c4ee367ca9f051408dd36ec5925a7ecf6a616
    key=2c07cf018d00cf99f3867aee7800a1026aefb5ba3242ae41ae619f673e91f683
    ./form --assembly-set --architecture "2:$profile:$key GrantEntry Grant" GrantEntry.form asm
    as --64 -o entry.o asm/GrantEntry.s
    as --64 -o grant.o asm/Grant.s
    ld -m elf_x86_64 -z noexecstack -o form-grant entry.o grant.o
    cmp form "$root/form"
    for f in Grant*.form; do cmp "$f" "$here/$f"; done
)
mv -fT -- "$work/form-grant" "$1"
