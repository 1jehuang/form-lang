#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
o=$(mktemp -d); trap 'rm -rf "$o"' EXIT
q=${QEMU:-$(command -v qemu-system-riscv64 || echo "$HOME/.local/qemu-rv/usr/bin/qemu-system-riscv64")}
clang --target=riscv64-none-elf -march=rv64im_zicsr -mabi=lp64 -fuse-ld=lld -nostdlib -Wl,-Ttext=0x80000000,-e,_start,--no-relax probe.S -o "$o/probe"
"$q" --version | sed -n '1p'
result=$(timeout 15 "$q" -M virt -cpu rv64 -m 128M -smp 1 -bios none -nographic -icount shift=0 -kernel "$o/probe")
printf 'minstret deltas (nop, ECALL): %s\n' "$result"
[[ $result == '2 1' ]]
