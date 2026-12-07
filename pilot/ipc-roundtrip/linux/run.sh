#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=${IPC_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/formlang-ipc-linux}
cache=$(realpath -m "$cache")
rounds=${1:-256}; [[ $rounds =~ ^[0-9]+$ ]] || exit 2
: "${ZIG:=$cache/pyzig/ziglang/zig}" "${QEMU:=$cache/usr/bin/qemu-system-riscv64}" "${BIOS:=$cache/usr/share/qemu/opensbi-riscv64-generic-fw_dynamic.bin}" "${IMAGE:=$cache/Image}"
verify() { printf '%s  %s\n' "$1" "$2" | sha256sum -c -; }
verify 08f6dbe2dd3b1b411e26b65c27b89f780e8af5d3d0ef4cde84a9f3291e2440f2 "$IMAGE"
verify 894e2aef99590fc07ec6c60ab00282b8bc5d5d5bb2a1d0c6ada0c52df24274c0 "$BIOS"
verify a1328e0210c3e6f7b04bf38277281f619e5be202851b0c10468c533086563dcf "$QEMU"
[[ $("$ZIG" version) = 0.14.1 ]]
mkdir -p "$cache"; work=$(mktemp -d "$cache/run.XXXXXXXX"); echo "Artifacts: $work"; cd "$work"
cc=("$ZIG" cc -target riscv64-linux-musl -static -O2 -g0)
"${cc[@]}" -include "$here/timing.h" -Dmain=workload_main -c "$here/../workload.c" -o workload.o
"${cc[@]}" -Dmain=isolation_main -c "$here/../linux-isolation.c" -o isolation.o
"${cc[@]}" "-DROUND_TRIPS=\"$rounds\"" "$here/init.c" workload.o isolation.o -o init
chmod 755 init; touch -d @0 init
printf 'init\n' | cpio --quiet --reproducible --owner=0:0 -o -H newc > initramfs
sha256sum init initramfs "$here/../workload.c" "$here/../linux-isolation.c"
timeout 180 "$QEMU" -machine virt -cpu rv64 -accel tcg,thread=single -smp 1 -m 256M \
  -icount shift=0,align=off,sleep=off -bios "$BIOS" -kernel "$IMAGE" -initrd initramfs \
  -append 'console=ttyS0 rdinit=/init nokaslr panic=-1' -nographic -monitor none \
  -nic none -no-reboot </dev/null | tee serial.log
tr -d '\r' <serial.log > serial.txt
grep -Fx 'isolation: peer write faulted and owner byte unchanged' serial.txt
grep -Ex 'IPC_BATCH virtual_timer_ticks=[0-9]+' serial.txt
grep -Fx "IPC_RESULT rounds=$rounds status=0" serial.txt
