#!/usr/bin/env bash
# After check-link and machine authentication. Only the four audited layouts.
set -euo pipefail
export LC_ALL=C
[[ ( $# == 2 || ( $# == 3 && $3 == --sites ) ) && -s $1 && -s $2 ]]
# Descriptor 3 is an internal, private plan for check-model. A nonzero
# status invalidates the entire plan; no user-visible partial map.
plan=
if [[ ${3-} == --sites ]]; then plan=/dev/fd/3; fi
checker=$(dirname "$0")/RawWork.awk
seal=$(sha256sum -- "$1" "$2" "$checker")
header=$(objdump -f -- "$1")
case $header in
  *'file format elf32-i386'*'start address 0x0010000c') mode=kernel ;;
  *'file format elf64-x86-64'*'start address 0x0000000000401000') mode=linux ;;
  *'file format elf64-x86-64'*'start address 0x'*)
    mode=binder
    start=${header##*start address }
    [[ $start =~ ^0x00000000[0-9a-f]{8}$ && $start -gt 0x401000 ]]
    ;;
  *) echo 'unknown raw image or entry' >&2; exit 1 ;;
esac
{
  nm --defined-only -- "$1"
  if [[ $mode == binder ]]; then
    objdump -h -- "$1" | awk '$2==".text" {print "TEXT",$4,$3}'
  fi
  echo CODE
  if [[ $mode == kernel ]]; then
    objdump -s -j .text --stop-address=0x10000c -- "$1" |
      awk '$1=="100000" && $2=="02b0ad1b" && $3=="03000000" && $4=="fb4f52e4" {ok++} END {exit ok!=1}'
    objdump -dwz -j .text -m i386 --start-address=0x10000c --stop-address=0x100125 -- "$1"
    start=0x100125 end=0x1006bf
  elif [[ $mode == linux ]]; then
    # Both veneers export their first helper at _start + 26.
    helper=$(nm --defined-only -- "$1" | awk '$1=="000000000040101a" && $2=="T" {print $3}')
    case $helper in
      fk_3_tenantRead) start=0x401000 end=0x401040 ;;
      fk_3_fpOnStack) start=0x401000 end=0x401057 ;;
      *) exit 1 ;;
    esac
  else
    # BindHost is last. Decode through the actual end, without truncation.
    end=0x100000000
  fi
  objdump -dwz -j .text -m i386:x86-64 --start-address=$start --stop-address=$end -- "$1"
} | awk -v plan="$plan" -v entry="${header##*start address 0x}" -v mode="$mode" -f "$checker" "$2" -
[[ $(sha256sum -- "$1" "$2" "$checker") == "$seal" ]]
