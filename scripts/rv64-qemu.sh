#!/usr/bin/env bash
# Build RV64 images of Sys programs, boot them in qemu-system-riscv64 virt and
# check UART output and retired instructions against the Lean predictions.
set -euo pipefail
O=${1:-${TMPDIR:-/tmp}/formlang-rv64}
Q=${QEMU:-$(command -v qemu-system-riscv64 || echo ~/.local/qemu-rv/usr/bin/qemu-system-riscv64)}
lake build rv64boot >/dev/null
lake exe rv64boot "$O"
run() { timeout 30 "$Q" -M virt -bios none -nographic -icount shift=0 -kernel "$O/$1.elf"; }
base=$(run empty | sed -n 's/.*instret=\([0-9]*\).*/\1/p' | tr -d '\r')
overhead=$((base - 1))   # empty payload = the single halting ecall
fail=0
for p in kernel store-zero form-kernel; do
  out=$(run "$p" | tr -d '\r')
  got=$(sed -n 's/.*instret=\([0-9]*\).*/\1/p' <<<"$out")
  pred=$(sed -n 's/rv_dynamic_pred=//p' "$O/$p.expect")
  uart=$(sed -n 's/^uart=//p' "$O/$p.expect")
  text=$(printf '%s' "$out" | sed '/\[rv64\]/d')
  echo "$p: measured=$((got - overhead)) predicted=$pred (monitor overhead $overhead)"
  [ "$((got - overhead))" = "$pred" ] || { echo "  MISMATCH instret"; fail=1; }
  if [[ $p == form-kernel && $text != AMPSCI ]]; then
    echo "  independent kernel oracle expected AMPSCI, got [$text]"; fail=1
  fi
  if [[ $p == store-zero ]]; then
    [[ $((got - base)) == 1 ]] || { echo '  expected one payload instruction above empty'; fail=1; }
  fi
  want=$(printf "$(sed 's/^"//; s/"$//' <<<"$uart")")
  [ "$text" = "$want" ] || { echo "  MISMATCH uart: got [$text] want [$want]"; fail=1; }
done
exit $fail
