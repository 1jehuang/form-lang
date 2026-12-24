#!/usr/bin/env bash
# Native proof stage of check-service-proofs.sh. The frozen inventory is
# read as data, never invoked as a checker. No file or release certification.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-service.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

# Do not admit evidence from a pre-existing plain --check cache.
(
    cd "$work"
    for name in BootPortSetup ServicePilotPorts Temporal TenantTable Bytes DeviceBoundary \
        MemoryAccess KResidentRateBucket KServiceArbiter KServiceWire KGuest KService \
        KServiceLedger KServiceSession KServiceAdmission ServicePump ServicePumpWitness; do
        PATH='' "$root/form" --check "$root/FormLang/$name.form" >/dev/null
    done
)
python3 -B scripts/check-krate-1e9.py
python3 -B scripts/check-kbootpages-form.py
python3 -B scripts/check-form-audit.py --self-test
python3 -B scripts/check-kservice-ports.py
python3 -B scripts/check-kservicepump-form.py
