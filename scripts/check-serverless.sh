#!/usr/bin/env bash
# Development evidence only. No deployment, no network service, no Rust checkout.
set -euo pipefail
# Tests provision only throwaway accounts. Never use the operator's anchor root.
unset FORM_ANCHOR_ROOT
cd "$(dirname "$0")/.."
scripts/form-kernel.sh
lake env lean --run scripts/kwake/Check.lean
lake env lean --run scripts/kguest/Test.lean
scripts/kscrub.sh
bash scripts/kadmission/check.sh
scripts/formboot/test.sh
scripts/serverless.sh
python3 -B -Werror scripts/kernel/test_objects.py
scripts/check-service-proofs.sh .lake/serverless/paired.elf
scripts/check-resident.sh
# Keep compile failures visible even if Lake sends them to stdout.
log=$(mktemp "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-service.XXXXXXXX")
trap 'rm -f -- "$log"' EXIT
lake build FormLang.Backend.X64DistanceResume FormLang.Backend.X64Bitset \
    FormLang.Sys.KReservation FormLang.Sys.KBuffer FormLang.Backend.X64Reference >"$log" 2>&1 || { tail -100 "$log"; exit 1; }
lake env lean scripts/kdistance/Check.lean
# KReservation is proved in Form. The lake target above stays only because
# scripts/serverless/Audit.lean and KServiceRecovery still import the Lean module.
./form --check FormLang/NatKReservation.form >/dev/null
python3 scripts/kbuffer/check.py
scripts/kprocess/check.sh
bash scripts/kproc/check.sh
python3 scripts/kjournal/check.py
scripts/kserial/test.sh
scripts/krx/test.sh
scripts/kowned/run.sh
scripts/kpartition/check.sh
lake env lean --run scripts/kreceipt/Test.lean .lake/serverless/paired.elf
bash scripts/kbootquota/check.sh .lake/serverless/paired.elf
scripts/kclone/run.sh
python3 scripts/kstore/check.py
python3 scripts/kpacket/check.py
lake env lean scripts/serverless/Audit.lean
lake env lean --run scripts/kguest/X64Guest.lean
scripts/kinvoke/check.sh
scripts/kreset/check.sh
scripts/kresetlow/check.sh
python3 scripts/kreset/linked.py
python3 scripts/kpages/test.py .lake/serverless/paired.elf
python3 -m unittest discover -s scripts/serverless -v
python3 scripts/serverless/soak.py --boots 20 --seed 17
python3 -B scripts/formservice/test_review.py
printf 'Form serverless development checks passed. Production release remains blocked.\n'
