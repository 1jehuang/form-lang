#!/usr/bin/env bash
# No QEMU, hardware tests, compiler-produced guest execution or benchmarks.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo 'usage: scripts/check-service-proofs.sh [paired.elf]' >&2; exit 2; fi
log=$(mktemp "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-proof.XXXXXXXX")
trap 'rm -f -- "$log"' EXIT
lake build FormLang.Architecture.ServiceLoader \
    FormLang.Architecture.ServiceReuse \
    FormLang.Architecture.ServicePreempt \
    FormLang.Sys.KServiceSession \
    FormLang.Sys.KServiceAdmission FormLang.Sys.KServicePrefix \
    FormLang.Sys.KServiceMailbox \
    FormLang.Architecture.ServicePilotReset \
    FormLang.Architecture.ServicePilotReturn \
    FormLang.Architecture.ServicePilotTerminal \
    FormLang.Architecture.ServicePilotWipe \
    FormLang.Architecture.ServicePilotConsole \
    FormLang.Architecture.ServicePilotStart \
    FormLang.Architecture.ServicePilotEnter \
    FormLang.Architecture.ServicePilotDenied \
    FormLang.Architecture.ServicePilotSerial \
    FormLang.Architecture.ServicePilotHandler \
    FormLang.Architecture.ServicePilotIDT \
    FormLang.Architecture.ServicePilotMode \
    FormLang.Architecture.ServicePilotPorts \
    FormLang.Architecture.ServicePilotCode \
    FormLang.Sys.KServiceWordImage \
    FormLang.Sys.KServiceDeviceImage \
    FormLang.Sys.KServiceAckWire \
    FormLang.Sys.KServiceWindow \
    FormLang.Sys.KServiceStream \
    FormLang.Sys.KServicePacketAccess \
    FormLang.Architecture.ServicePilotFrame \
    FormLang.Architecture.ServicePilotRestore \
    FormLang.Architecture.ServiceTimerChain \
    FormLang.Sys.KServiceFraming \
    FormLang.Sys.KServiceMailboxProgress \
    FormLang.Sys.KServiceMailboxPrivacy \
    FormLang.Sys.KServiceMailboxBounds \
    FormLang.Sys.KServiceSlotLayout \
    FormLang.Sys.KServiceSlotPublish \
    FormLang.Architecture.ServiceReuseChain \
    FormLang.Architecture.ServiceLoaderTrace \
    FormLang.Architecture.BootInputWitness >"$log" 2>&1 || { tail -100 "$log"; exit 1; }
lake env lean scripts/proof-witness/Audit.lean
lake env lean scripts/proof-witness/Pump.lean
if (( $# )); then
    FORM_PROOF_IMAGE=$1 lake env lean scripts/proof-witness/Check.lean
else
    echo 'Symbolic and embedded image proofs passed. No file-specific witness requested.'
fi
echo 'Development proofs only. No continuous hardware or release certification.'
