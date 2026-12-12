#!/usr/bin/env bash
# Development evidence only. No deployment, no network service, no Rust checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/form-kernel.sh
lake env lean --run scripts/kwake/Check.lean
lake env lean --run scripts/kguest/Test.lean
scripts/kscrub.sh
bash scripts/kadmission/check.sh
scripts/formboot/test.sh
scripts/serverless.sh
python3 scripts/kpages/test.py .lake/serverless/paired.elf
python3 scripts/serverless/test_ingress.py
python3 scripts/serverless/test_limits.py
printf 'Form serverless development checks passed. Production release remains blocked.\n'
