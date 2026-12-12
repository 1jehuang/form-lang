#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || ! -f $1 ]]; then
    echo "usage: $0 path/to/form_carve.o" >&2
    exit 2
fi
src=$(cd "$(dirname "$0")/formboot" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
as --64 -o "$build/boot.o" "$src/boot.S"
ld -m elf_x86_64 -z max-page-size=4096 -T "$src/kernel.ld" \
    -o "$build/kernel" "$build/boot.o" "$(realpath -- "$1")"
# QEMU's Multiboot loader expects ELF32. All 64-bit relocations are resolved.
objcopy -O elf32-i386 "$build/kernel" "$build/boot.elf"
status=0
timeout 15s qemu-system-x86_64 -accel tcg -m 32M -display none -monitor none \
    -serial stdio -no-reboot -device isa-debug-exit,iobase=0xf4,iosize=4 \
    -kernel "$build/boot.elf" >"$build/serial" || status=$?
cat "$build/serial"
# isa-debug-exit returns (value << 1) | 1. Reset, timeout and errors fail closed.
if [[ $status != 33 ]] || ! grep -Fxq 'FORM BOOT PASS' "$build/serial"; then
    echo "form boot failed (QEMU status $status)" >&2
    exit 1
fi
