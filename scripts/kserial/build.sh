#!/usr/bin/env bash
# Only assembled Form bytes may reach .incbin. TX: Form (scripts/kserial/image.py)
# checks KSerial.form and compares the candidate with the proved ksTxBytes.
# RX: legacy Lean image gate (KSerialRx has no Form port yet, OPEN).
set -euo pipefail
case "$#:${2-}" in
    2:tx) src=scripts/kserial ;;
    2:rx) src=scripts/krx; module=FormLang.Sys.KSerialRx ;;
    *) echo "usage: $0 BUILD_DIRECTORY tx|rx" >&2; exit 2 ;;
esac
dir=$(cd -- "$1" && pwd -P)
cd "$(dirname "$0")/../.."
out="$dir/$2.bin"
if [[ -e $out || -L $out ]]; then
    echo "refusing to overwrite $out" >&2
    exit 1
fi
work=$(mktemp -d "$dir/.$2.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
sha256sum --check bootstrap/form.sha256
# Only these two raw machine fixtures lack a Form model. The final bytes
# must pass their Lean image gate below before being exposed to the caller.
./form --assembly "$src/$2.form" "$work/$2.s" --unverified
as --64 --fatal-warnings -o "$work/$2.o" "$work/$2.s"
# The fixture includes raw .text in long mode, with no relocation step.
if ! LC_ALL=C readelf -Wr "$work/$2.o" | grep -Fx 'There are no relocations in this file.' >/dev/null; then
    echo "$2: expected a relocation-free guest image" >&2
    exit 1
fi
objcopy -O binary -j .text "$work/$2.o" "$work/$2.bin"
if [[ $2 == tx ]]; then
    python3 -B scripts/kserial/image.py "$work/$2.bin"
else
    lake build "$module" >"$work/build.log" 2>&1 || { tail -100 "$work/build.log" >&2; exit 1; }
    lake env lean --run "$src/Test.lean" "$work/$2.bin"
fi
ln -T -- "$work/$2.bin" "$out"
