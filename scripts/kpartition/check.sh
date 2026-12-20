#!/usr/bin/env bash
# kpartition gate without Lean: Form checks the KPartition port
# (FormLang/KPartition.form) and the concrete cases of the retired Test.lean
# (FormLang/KPartitionCases.form: calls a, b and nine denials with their
# receipts; FormLang/KPartitionSched.form: copied bytes of b and of the
# schedules a;b and b;a). Each required theorem must be checked by term.
set -euo pipefail
cd "$(dirname "$0")/../.."
need() {
  local file=$1; shift
  local log
  log=$(./form --check "$file")
  if grep -q 'failed\|unknown' <<<"$log"; then
    grep -v '^checked ' <<<"$log" >&2 || true
    echo "kpartition: $file rejected" >&2
    exit 1
  fi
  for d in "$@"; do
    if ! grep -qx "checked $d by term" <<<"$log"; then
      echo "kpartition: $d not proved" >&2
      exit 1
    fi
  done
}
need FormLang/KPartition.form kq_parallel kq_separation kq_total kq_checked \
  kq_disjoint kq_guarded kq_wrong_tenant kq_outcome
need FormLang/KPartitionCases.form kt_recv_a kt_recv_b kt_recv_bad1 kt_recv_bad2 \
  kt_recv_bad3 kt_recv_bad4 kt_recv_bad5 kt_recv_bad6 kt_recv_bad7 kt_recv_bad8 \
  kt_recv_bad9 kt_a_0 kt_a_1 kt_a_2 kt_a_lo kt_a_hi
need FormLang/KPartitionSched.form kt_b_0 kt_b_1 kt_b_2 kt_b_lo kt_b_hi \
  kt_ab_0 kt_ab_1 kt_ab_2 kt_ba_0 kt_ba_1 kt_ba_2
echo "PASS: kpartition (3 schedules, 9 denials, receipts and copied bytes)"
