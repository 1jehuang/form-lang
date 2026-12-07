#!/usr/bin/env bash
# Unprivileged downloads only. Requires x86_64 Arch-compatible QEMU host libraries.
set -euo pipefail
cache=${IPC_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/formlang-ipc-linux}
mkdir -p "$cache"; cd "$cache"
fetch() {
  local name=$1 hash=$2 url check=""
  shift 2
  check=$(printf '%s  %s' "$hash" "$name")
  if sha256sum -c --status <<<"$check" 2>/dev/null; then return; fi
  for url in "$@"; do
    if curl -fLsS --retry 3 -o "$name.part" "$url" &&
       printf '%s  %s.part\n' "$hash" "$name" | sha256sum -c -; then
      mv "$name.part" "$name"; return
    fi
  done
  echo "No verified download for $name" >&2; return 1
}
fetch Image 08f6dbe2dd3b1b411e26b65c27b89f780e8af5d3d0ef4cde84a9f3291e2440f2 \
 https://deb.debian.org/debian/dists/trixie/main/installer-riscv64/20250803/images/netboot/debian-installer/riscv64/linux
for spec in 'qemu-system-riscv f5a1ab988d594686ee0e039976201c3e76a4b3db76b388612bd76c639edac9df' \
 'qemu-system-riscv-firmware 093c0e1d3f8db61fff987d9be37c88f6d3f1a9713bb45a4657c7bd09466b6da8'; do
  read -r pkg hash <<<"$spec"; f=$pkg-11.1.4-1-x86_64.pkg.tar.zst
  fetch "$f" "$hash" "https://geo.mirror.pkgbuild.com/extra/os/x86_64/$f" "https://archive.archlinux.org/packages/q/$pkg/$f"
  tar -xf "$f" usr
 done
wheel=ziglang-0.14.1-py3-none-manylinux_2_12_x86_64.manylinux2010_x86_64.musllinux_1_1_x86_64.whl
fetch "$wheel" 6eb9d4d759b292c83810dbee2e9e8e3fbfbf01d864e6e9811bae711fd74e1c2f \
 "https://files.pythonhosted.org/packages/9d/ef/494f128ea7ec3345850bbd75d2cb7b987006fb5601c37543e8fa83e5e3d4/$wheel"
unzip -oq "$wheel" -d pyzig; chmod +x pyzig/ziglang/zig
