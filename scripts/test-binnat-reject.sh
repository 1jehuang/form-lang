#!/bin/sh
# BinNat.form must check, and a wrong arithmetic decide must be rejected.
set -e
cd "$(dirname "$0")/.."
./form --check FormLang/BinNat.form >/dev/null
t=FormLang/ZzBinNatReject$$.form
trap 'rm -f "$t"' EXIT
printf 'import BinNat\ntheorem bin_wrong : Holds (neq (nadd p128 c2) p128) by decide\n' > "$t"
if ./form --check "$t" >/dev/null 2>&1; then echo "FAIL: wrong decide accepted"; exit 1; fi
echo "binnat reject ok"
