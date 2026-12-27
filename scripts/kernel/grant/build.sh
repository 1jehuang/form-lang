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
    profile=22762aa2aaa51506a5895a6e0f28a615aad6693758e8657907f810a83c3a6836
    key=7de8cb476e53b5287fc57f9992bcf37a329b8a394da55464ddf9db13b09e35d8
    ./form --assembly-set --architecture "2:$profile:$key GrantEntry Grant" GrantEntry.form asm
    as --64 -o entry.o asm/GrantEntry.s
    as --64 -o grant.o asm/Grant.s
    ld -m elf_x86_64 -z noexecstack -o form-grant entry.o grant.o
    cmp form "$root/form"
    for f in Grant*.form; do cmp "$f" "$here/$f"; done
)
mv -fT -- "$work/form-grant" "$1"
