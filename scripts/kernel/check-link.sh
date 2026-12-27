#!/usr/bin/env bash
# Run after Seal.form on the same private ELF. The reference pass in linked.py
# checks the independently reconstructed program behind this commitment. Do
# not compute a replacement pin from the executable during a build.
set -euo pipefail
export LC_ALL=C
src=$(dirname "$0")
image=$1

payload() {
  local i kind off va pa files mem flags align
  # Includes each final NUL. The independent linked.inventory pass derives
  # this span from the source strings, not from segment alignment.
  local -r named=5074
  cat "$src/Architecture.form"
  for i in 1 2 3; do
    read -r kind off va pa files mem flags align < <(
      od -An -tu4 -j $((52 + 32*i)) -N32 -w32 "$image"
    )
    # Seal has already checked the mapping, including the optional note.
    # Bind all named read-only data. Omit only trailing alignment and GNU
    # property metadata which depend on the linker, not the Form program.
    if (( i == 2 )); then
      (( files >= named && mem >= named ))
      files=$named
      mem=$named
    fi
    printf '%u %u %u %u %u %u %u %u\n' "$kind" "$off" "$va" "$pa" "$files" "$mem" "$flags" "$align"
    dd if="$image" iflag=skip_bytes,count_bytes skip="$off" count="$files" status=none
  done
}
payload | sha256sum -c --status "$src/linked.sha256"
