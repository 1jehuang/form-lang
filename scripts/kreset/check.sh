#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kreset.XXXXXXXX")
mut=FormLang/ZzKResetMut.form
trap 'rm -rf -- "$out"; rm -f -- "$mut"' EXIT
# Form replacement for the legacy check.lean: X64Scrub chain plus the dirty
# 1024-word witness (krc_example). Form has no axioms, so the Lean axiom audit
# is the closure check itself.
./form --check FormLang/KResetCheck.form >/dev/null
# DATA mutant: word 1022 instead of 1023 must be rejected at krc_a1 (address 8184).
orig='def krc1023 : N := (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 nz))))))))))'
test "$(grep -cxF "$orig" FormLang/KResetCheck.form)" = 1
sed 's/^def krc1023 : N := (n1 (n1 /def krc1023 : N := (n0 (n1 /' FormLang/KResetCheck.form >"$mut"
if cmp -s FormLang/KResetCheck.form "$mut"; then echo "kreset mutant did not apply" >&2; exit 1; fi
if mout=$(./form --check "$mut" 2>&1); then echo "kreset mutant was accepted" >&2; exit 1; fi
grep -q "declaration krc_a1 failed" <<<"$mout" || { echo "kreset mutant rejected elsewhere: $mout" >&2; exit 1; }
# Form counterparts of Lean lowers and execute (simulate_prefix OPEN, see header).
./form --check FormLang/KResetMap.form >/dev/null
sed 's/^theorem kr_lowers : Eq XLR (lowerA scCode (x1 xret))/theorem kr_lowers : Eq XLR (lowerA scCode xlnil)/' FormLang/KResetMap.form >"$mut"
if cmp -s FormLang/KResetMap.form "$mut"; then echo "kreset map mutant did not apply" >&2; exit 1; fi
if mout=$(./form --check "$mut" 2>&1); then echo "kreset map mutant was accepted" >&2; exit 1; fi
grep -q "declaration kr_lowers failed" <<<"$mout" || { echo "kreset map mutant rejected elsewhere: $mout" >&2; exit 1; }
# Use the same checked Form source as the service, not a second implementation of reset.
python3 -B scripts/kernel/objects.py "$out" Reset
cc -std=c11 -O2 -Wall -Wextra -Werror -Wl,-z,noexecstack \
  scripts/kreset/native.c "$out/reset.o" -o "$out/check"
timeout 30s "$out/check"
