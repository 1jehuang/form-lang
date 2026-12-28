#!/usr/bin/env bash
# A *test-only* supervisor and actors on the actual shipping gates. Build
# through the same checked linker; no fixture is in the product inventory.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p -- "$1"
out=$(cd "$1" && pwd)
work=$(mktemp -d "$out/.scenario.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cd "$work"
mkdir src
cp "$here"/../*.form src/
cp "$here"/*.form src/
# Keep the exact runtime stanzas, including the statement of every law.
sed '/^module FpDispatch /,$d' src/FipProfile.form >runtime
cat runtime "$here/Scenario.profile" >src/FipProfile.form
bash "$here/../link.sh" "$work" 4e3cca7efe67328ec9c0e642d3541ccf1095f1c7c911eb8c9fdd451d74459bba --scenario
# The C record inspector, unlike form-fip, is a native test oracle. Reuse
# the same objects but keep the CRT's _start and our inspector's main.
objcopy --redefine-sym _start=fip_test_start FpEntry.o entry.o
TMPDIR=$work cc -Wall -Wextra -Werror -std=c11 -no-pie "$here/records.c" \
    entry.o App*.o Fp[!E]*.o FpExchange.o -o records
./records
mv -T -- form-fip "$out/scenario"
