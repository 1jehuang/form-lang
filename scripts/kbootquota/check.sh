#!/usr/bin/env bash
# kbootquota gate without Lean: Form checks the KBootQuota port
# (FormLang/KBootQuota.form: launch, stale, retire, start, start_iff,
# endService, paired, ingress), then test.py checks the linked wrapper sites,
# symbols and gas words of the paired image against the same layout constants.
set -euo pipefail
cd "$(dirname "$0")/../.."
log=$(./form --check FormLang/KBootQuota.form)
for d in kbq_paired kbq_ingress kbq_endService; do
  if grep -q 'failed\|unknown' <<<"$log" || ! grep -qx "checked $d by term" <<<"$log"; then
    grep -v '^checked ' <<<"$log" >&2 || true
    echo "kbootquota: $d not proved" >&2
    exit 1
  fi
done
out=$(mktemp -d "${TMPDIR:-/tmp}/kbootquota.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
python3 scripts/kbootquota/test.py "$out" "${1:-.lake/serverless/paired.elf}"
