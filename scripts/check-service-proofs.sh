#!/usr/bin/env bash
# No QEMU, hardware tests, compiler-produced guest execution or benchmarks.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo 'usage: scripts/check-service-proofs.sh [paired.elf]' >&2; exit 2; fi
python3 scripts/kernel/check-imports.py --self-test >/dev/null
python3 scripts/kernel/check-imports.py
# Form ports of the self-contained witness imports (no Lean, no axioms).
./form --check FormLang/BootPortSetup.form >/dev/null
./form --check FormLang/ServicePilotPorts.form >/dev/null
# Form ports of service-closure leaves (Lean originals stay until the audit is ported).
for root in Temporal TenantTable Bytes DeviceBoundary MemoryAccess KResidentRateBucket KServiceArbiter KServiceWire KGuest KService KServiceLedger KServiceSession KServiceAdmission; do ./form --check "FormLang/$root.form" >/dev/null; done
# KResidentRateBucket at the Lean period 1e9: literal pin and mutant.
python3 -B scripts/check-krate-1e9.py >/dev/null
python3 -B scripts/check-kbootpages-form.py >/dev/null
# KServiceWire mutants: each copy must be rejected at the named declaration.
wire_mutant() {
    local name=$1 decl=$2 expr=$3 mut=FormLang/ZzM4Wire$1Mut.form out
    sed "$expr" FormLang/KServiceWire.form >"$mut"
    if cmp -s FormLang/KServiceWire.form "$mut"; then rm -f -- "$mut"; echo "wire mutant $name did not apply" >&2; exit 1; fi
    if out=$(./form --check "$mut" 2>&1); then rm -f -- "$mut"; echo "wire mutant $name was accepted" >&2; exit 1; fi
    rm -f -- "$mut"
    grep -q "declaration $decl failed" <<<"$out" || { echo "wire mutant $name rejected elsewhere: $out" >&2; exit 1; }
}
wire_mutant Enc enc_eq 's/(pick N (Req_cancel q) k1 nz) (Req_input q) (bsLen (Req_code q)) (Req_code q))$/(pick N (Req_cancel q) nz k1) (Req_input q) (bsLen (Req_code q)) (Req_code q))/'
wire_mutant App putW_app 's/natInd PA (fun (n : N) (t x : BS) => eq_refl (bsApp t x))/natInd PA (fun (n : N) (t x : BS) => eq_refl x)/'
# KServiceSession mutant: the non-owner branch of pg_bad must not type-check with a wrong proof.
sess_mut=FormLang/ZzM4SessMut.form
sed 's/(fun (hn : Same (eqN i (FR_o f)) no) => ih)/(fun (hn : Same (eqN i (FR_o f)) no) => ih ih)/' FormLang/KServiceSession.form >"$sess_mut"
if cmp -s FormLang/KServiceSession.form "$sess_mut"; then rm -f -- "$sess_mut"; echo "session mutant did not apply" >&2; exit 1; fi
if sess_out=$(./form --check "$sess_mut" 2>&1); then rm -f -- "$sess_mut"; echo "session mutant was accepted" >&2; exit 1; fi
rm -f -- "$sess_mut"
grep -q "declaration pg_bad failed" <<<"$sess_out" || { echo "session mutant rejected elsewhere: $sess_out" >&2; exit 1; }
# KServiceAdmission mutant: reserve must spend a global slot.
adm_mut=FormLang/ZzM4AdmMut.form
sed 's/=> cr (pred (Cr_s c)) (fun/=> cr (Cr_s c) (fun/' FormLang/KServiceAdmission.form >"$adm_mut"
if cmp -s FormLang/KServiceAdmission.form "$adm_mut"; then rm -f -- "$adm_mut"; echo "admission mutant did not apply" >&2; exit 1; fi
if adm_out=$(./form --check "$adm_mut" 2>&1); then rm -f -- "$adm_mut"; echo "admission mutant was accepted" >&2; exit 1; fi
rm -f -- "$adm_mut"
grep -q "declaration acc_take failed" <<<"$adm_out" || { echo "admission mutant rejected elsewhere: $adm_out" >&2; exit 1; }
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
./form --check FormLang/ServicePumpWitness.form >/dev/null
# Form port of Sys/KServicePump.lean (five theorems on the shipped pump, DATA mutant).
python3 -B scripts/check-kservicepump-form.py
if (( $# )); then
    FORM_PROOF_IMAGE=$1 lake env lean scripts/proof-witness/Check.lean
    FORM_PROOF_IMAGE=$1 lake env lean scripts/proof-witness/Run.lean
    python3 scripts/kpages/inventory.py "$1"
else
    echo 'Symbolic and embedded image proofs passed. No file-specific witness requested.'
fi
echo 'Development proofs only. No continuous hardware or release certification.'
