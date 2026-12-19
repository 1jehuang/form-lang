#!/usr/bin/env bash
# No QEMU, hardware tests, compiler-produced guest execution or benchmarks.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo 'usage: scripts/check-service-proofs.sh [paired.elf]' >&2; exit 2; fi
lean --run scripts/kernel/Imports.lean
# Form ports of the self-contained witness imports (no Lean, no axioms).
./form --check FormLang/BootPortSetup.form >/dev/null
./form --check FormLang/ServicePilotPorts.form >/dev/null
# Form ports of service-closure leaves (Lean originals stay until the audit is ported).
for root in Temporal TenantTable Bytes DeviceBoundary MemoryAccess KResidentRateBucket KServiceArbiter KServiceWire KGuest KService KServiceLedger; do ./form --check "FormLang/$root.form" >/dev/null; done
python3 -B scripts/check-service-platform.py --self-test
log=$(mktemp "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-proof.XXXXXXXX")
trap 'rm -f -- "$log"' EXIT
# Build the actual witness imports. A second hand-maintained list silently
# relied on .oleans from unrelated builds once the audit grew.
mapfile -t proof_modules < <(awk '$1 == "import" && $2 ~ /^FormLang\./ {print $2}' \
    scripts/proof-witness/{Audit,PilotAudit,Pump,Check,Run}.lean scripts/kernel/Audit.lean | LC_ALL=C sort -u)
(( ${#proof_modules[@]} )) || { echo 'no witness imports found' >&2; exit 1; }
lake build "${proof_modules[@]}" >"$log" 2>&1 || { tail -100 "$log"; exit 1; }
lake env lean scripts/proof-witness/Audit.lean
lake env lean scripts/proof-witness/PilotAudit.lean
lake env lean scripts/kernel/Audit.lean
# Form port of scripts/proof-witness/Pump.lean (about 11s, decided by kernel evaluation).
./form --check FormLang/ServicePump.form >/dev/null
if (( $# )); then
    FORM_PROOF_IMAGE=$1 lake env lean scripts/proof-witness/Check.lean
    FORM_PROOF_IMAGE=$1 lake env lean scripts/proof-witness/Run.lean
    python3 scripts/kpages/inventory.py "$1"
else
    echo 'Symbolic and embedded image proofs passed. No file-specific witness requested.'
fi
echo 'Development proofs only. No continuous hardware or release certification.'
