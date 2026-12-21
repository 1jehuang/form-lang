#!/usr/bin/env bash
# Execute the self-hosted compiler, then certify that exact handler output.
set -euo pipefail
cd "$(dirname "$0")/.."
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kernel-compiler.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
# Proof of Architecture/KernelCompiler in Form. The checker rejects import
# closures over 1 MiB of source, and its effective limit is a few KB below the
# byte sum (observed: 1,043,561 passed, ~1,043,750 failed). At 36d26c6b the
# KernelCompiler closure was 1,040,014 bytes. Fail early with a clear message.
python3 -B - <<'PY'
import os, re, sys
def closure(root):
    seen, todo = set(), [root]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        for line in open(f'FormLang/{m}.form'):
            r = re.match(r'import (\S+)', line)
            if r:
                todo.append(r.group(1))
    return sum(os.path.getsize(f'FormLang/{m}.form') for m in seen)
limit = 1043000
for root in ('KernelCompiler', 'KernelAccept', 'KernelProbe'):
    n = closure(root)
    print(f'{root} closure {n} bytes (guard {limit}, cap 1048576)')
    if n > limit:
        sys.exit(f'{root}: import closure {n} bytes is at the checker cap; '
                 'split unused declarations out of the shared closure '
                 '(see FrontPipelineReject, FrontSpanGuardReject) instead of raising the cap')
PY
for m in KernelAccept KernelAcceptBin KernelAcceptBinEq KernelCompiler KernelProbe; do
  out=$(./form --check "FormLang/$m.form" 2>&1) || { printf '%s\n' "$out" >&2; echo "FormLang/$m.form rejected" >&2; exit 1; }
done
scripts/bootstrap.sh "$d/compiler"
bash scripts/formrace/handler.sh "$d"
