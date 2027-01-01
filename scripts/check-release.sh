#!/usr/bin/env bash
# Check the approved specs with the shipped Form host. Re-seal experiments
# live only in temporary directories. No external prover or Git edits.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 scripts/check-release-inputs.py
sha256sum -c bootstrap/form.sha256
# Reseal tests build temporary compilers. Start from the exact pinned
# checker, not an unbuilt or partly edited set of bootstrap sources.
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-release.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
./form --rebuild "$work/form"
cmp form "$work/form"
# The pinned host must also implement its ISA in the actual RX segment.
python3 -IB scripts/check-linux-image.py "$work/form"
python3 -IB scripts/test-linux-image.py "$work/form"
python3 -B scripts/check-kernel-head.py "$work/form.isa" bootstrap/term.form
python3 -B scripts/test-kernel-head.py
python3 -B scripts/test-form-head.py
python3 -B scripts/test-form-diagnostics.py
python3 -B scripts/test-verified-default.py
python3 -B scripts/test-program-bounds.py
python3 -B scripts/test-source-contract.py
python3 -B scripts/test-architecture-invariant.py ./form
python3 -B scripts/test-architecture-compose.py ./form
python3 -B scripts/test-architecture-resources.py ./form
python3 -B scripts/test-external-contracts.py ./form
./form --check examples/flow/owned/Owned.form >/dev/null
python3 -IB scripts/kernel/test_invariant.py
# Check the same model as system publication, not a separately maintained
# inventory. Exercise both the CLI and the Form witness rejection paths.
bash scripts/kernel/check-model.sh --preflight
python3 -B scripts/test-model.py
python3 -B scripts/test-prefix.py
python3 -B scripts/test-work.py
python3 -B scripts/kernel/test_model.py
python3 -B scripts/check-native-encoding.py
./form --check FormLang/ReleaseArchitectureControls.form
./form --check FormLang/ReleaseAddControls.form
python3 scripts/test-release-form.py
python3 scripts/test-portable-release.py
python3 scripts/test-runtime-release.py NativeRelease
python3 scripts/test-runtime-publish.py Publish
python3 scripts/test-release-seal.py
python3 scripts/test-copy-release.py
python3 scripts/test-inline-release.py
python3 scripts/test-vertical-release.py
# Component proof only. Do not turn a reset check into a release claim.
python3 scripts/test-reset-release.py
