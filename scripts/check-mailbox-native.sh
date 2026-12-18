#!/usr/bin/env bash
# Offline differential check only. Runs generated Form objects on the host.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
src=scripts/proof-witness/native
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/mail-native.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Sys.KServiceDeviceImage FormLang.Backend.X64 FormLang.Sys.KScrub >/dev/null
python3 -B scripts/kernel/objects.py "$d" Reset Invoke
lake env lean --run scripts/proof-witness/MailVectors.lean "$d/images" >"$d/vectors"
flags=(-std=c11 -O2 -Wall -Wextra -Werror)
cc "${flags[@]}" -ffreestanding -fno-stack-protector -mno-red-zone -mgeneral-regs-only \
   -c "$src/mailbox.c" -o "$d/mailbox.o"
ld -r -z noexecstack -o "$d/pilot.o" "$d"/{mailbox,invoke,reset}.o
nm -u "$d/pilot.o" >"$d/undefined"
if [[ -s $d/undefined ]]; then cat "$d/undefined" >&2; exit 1; fi
cc "${flags[@]}" -Wl,-z,noexecstack "$src/replay.c" "$d/pilot.o" -o "$d/replay"
timeout 20s "$d/replay" "$d/images" <"$d/vectors"
cc "${flags[@]}" "$src/faults.c" "$d/mailbox.o" -o "$d/faults"
timeout 10s "$d/faults"
cc "${flags[@]}" -Wl,-z,noexecstack "$src/serial_faults.c" "$d/pilot.o" -o "$d/serial_faults"
timeout 20s "$d/serial_faults"
# Keep the checker honest: perturb the first expected slot count.
sed '0,/^state /s/^state [0-9]* /state 18446744073709551615 /' "$d/vectors" >"$d/bad"
if timeout 20s "$d/replay" "$d/images" <"$d/bad" >"$d/log" 2>&1; then exit 1; fi
grep -q '^event 1: expected ' "$d/log"
# Flip a padding byte of the unused second slot in the first image.
printf '\001' | dd of="$d/images" bs=1 seek=605 conv=notrunc status=none
if timeout 20s "$d/replay" "$d/images" <"$d/vectors" >"$d/log" 2>&1; then exit 1; fi
grep -q '^event 1: !memcmp(expected,' "$d/log"
echo 'PASS: 606 bytes per event, modified counter and padding rejected. Host only.'
