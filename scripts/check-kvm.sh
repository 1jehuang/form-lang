#!/usr/bin/env bash
# Local acceptance only. Requires /dev/kvm. No automatic software fallback.
set -euo pipefail
cd "$(dirname "$0")/.."
unset FORM_ANCHOR_ROOT
[[ -r /dev/kvm && -w /dev/kvm ]] || { echo 'accessible /dev/kvm required' >&2; exit 1; }
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-kvm.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
# Rebuild the exact paired artifact and native checker before using KVM.
scripts/serverless.sh
lake build FormLang.Sys.KCarveX64 FormLang.Backend.X64DispatchPlans >/dev/null
python3 -B scripts/serverless/kvm_accept.py
lake env lean --run scripts/formrace/emit.lean "$d/payload.o" >/dev/null
lake env lean --run scripts/formboot/Dispatch.lean "$d/dispatch.o" >/dev/null
bash scripts/formboot/qemu.sh "$d" normal kvm
bash scripts/formboot/qemu.sh "$d" spinner kvm
scripts/kprocess/check.sh kvm
scripts/kernel/build.sh
python3 -B -Werror scripts/kernel/test_machine.py --kvm
