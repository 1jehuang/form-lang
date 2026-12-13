#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d scripts/kbootquota/check.XXXXXXXX)
trap 'rm -rf -- "$out"' EXIT
lake env lean -R FormLang/Sys -o "$out/KBootQuota.olean" FormLang/Sys/KBootQuota.lean
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; python3 scripts/kbootquota/test.py "$1" "$2"' _ "$out" "${1:-.lake/serverless/paired.elf}"
