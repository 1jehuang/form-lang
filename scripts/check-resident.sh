#!/usr/bin/env bash
# One regenerated resident, no operator state and no installed service.
set -euo pipefail
cd "$(dirname "$0")/.."
unset FORM_ANCHOR_ROOT
scripts/kernel/build.sh
python3 -B -Werror scripts/kernel/test_linked.py -v
# The build checked the actual linked image. Check the general frame
# contracts and prove refusals on individual mutations of that image.
./form --check FormLang/KPrintFrameUse.form >/dev/null
python3 -B -Werror scripts/kprint/test_print.py .lake/serverless/form-kernel.elf
python3 -B -Werror scripts/kernel/test_linked_bytes.py -v
python3 -B -Werror scripts/kernel/test_object_bytes.py -v
python3 -B -Werror scripts/kernel/test_rv_bytes.py -v
lake env lean --run scripts/kernel/UserVectors.lean
lake env lean --run scripts/kernel/MachineFaults.lean scripts/kernel .lake/serverless/form-kernel.elf
.lake/build/bin/machineRun scripts/kernel .lake/serverless/form-kernel.elf
lake env lean --run scripts/kernel/ExecFixtures.lean scripts/kernel .lake/serverless
lake env lean --run scripts/kernel/ExecMutants.lean scripts/kernel .lake/serverless
python3 -B -Werror scripts/test-term-replay.py --ports
python3 -B -Werror scripts/kernel/test_review.py -v
python3 -B -Werror scripts/kernel/test_machine.py
python3 -B -Werror scripts/kernel/test_service.py -v
python3 -B -Werror scripts/kernel/test_serve.py -v
/usr/bin/python3 -IBS -Werror scripts/kernel/test_package.py -v
python3 -B -Werror scripts/kernel/test_media.py -v
printf 'Resident development checks passed. Neither hardware nor release qualification.\n'
