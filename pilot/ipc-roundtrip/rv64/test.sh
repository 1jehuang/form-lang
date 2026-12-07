#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
lake build FormLang.Sys.Lower FormLang.Backend.Rv64
lake env lean --run FormLang/Experiments/IpcRv64.lean "$out/send.S"
clang --target=riscv64-unknown-elf -march=rv64im_zicsr -mabi=lp64 -nostdlib -fuse-ld=lld \
  -Wl,--no-relax,-T,"$here/layout.ld" "$here/kernel.S" "$out/send.S" -o "$out/kernel.elf"
timeout 10 "${QEMU:-qemu-system-riscv64}" -accel tcg,one-insn-per-tb=on -d exec,nochain,int -D "$out/trace" -cpu rv64 -M virt -smp 1 -m 128M -bios none \
  -nographic -monitor none -kernel "$out/kernel.elf" | tee "$out/uart"
grep -Fxq 'PASS: 256 echoes; both peer loads/stores denied; owner sentinels intact' "$out/uart"
"${QEMU:-qemu-system-riscv64}" --version | head -1
sha256sum "$out/kernel.elf"
python3 "$here/count.py" "$out/kernel.elf" "$out/trace"
