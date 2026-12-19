#!/usr/bin/env bash
# One regenerated resident, no operator state and no installed service.
set -euo pipefail
cd "$(dirname "$0")/.."
unset FORM_ANCHOR_ROOT
scripts/kernel/build.sh
python3 -B -Werror scripts/kernel/test_linked.py -v
lake build FormLang.Backend.X64KernelPrintMemory
lake env lean --run scripts/kernel/PrintCheck.lean .lake/serverless/form-kernel.elf
python3 -B -Werror scripts/test-term-replay.py --ports
python3 -B -Werror scripts/kernel/test_review.py -v
python3 -B -Werror scripts/kernel/test_machine.py
python3 -B -Werror scripts/kernel/test_service.py -v
python3 -B -Werror scripts/kernel/test_serve.py -v
/usr/bin/python3 -IBS -Werror scripts/kernel/test_package.py -v
python3 -B -Werror scripts/kernel/test_media.py -v
printf 'Resident development checks passed. Neither hardware nor release qualification.\n'
