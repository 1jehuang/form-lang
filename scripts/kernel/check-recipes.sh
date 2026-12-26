#!/usr/bin/env bash
# Elaborate the exact resource the bootstrap compiler consumes, even for
# operand arms not exercised by this particular kernel. No cached proofs.
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
d=$(mktemp -d "${TMPDIR:-/tmp}/form-terms.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
(
  cd "$d"
  cp "$root"/FormLang/{BinNat,BinNatLeaf,Equality,MachineEvent,NatDivMod,Native,SystemAccess,SystemBits,SystemExec,SystemImage,SystemImageLaws,SystemInstruction,SystemLayout,SystemLink,SystemModel,SystemModelLaws,SystemPrefix,SystemPrefixLaws,SystemRam,SystemRecipe,SystemText,SystemWord,TsoBase,TsoLogic}.form .
  cp "$src"/recipes/Recipe{Alu,Call,Control,Memory}.form .
  awk -v recipes="$root/bootstrap/host.txt" -f "$src/Recipes.awk" </dev/null
  printf 'import Recipe%s\n' Alu Call Control Memory > Contracts.form
  "$root/form" --check Contracts.form > checked || { tail -5 checked >&2; exit 1; }
  awk '$1=="checked" && $3=="by" && $4=="term" {seen[$2]++}
       function need(n) {
           if (seen[n]!=1) {print "missing or duplicate recipe law " n > "/dev/stderr"; exit 1}
       }
       END {
           for (i=753;i<=759;i++) need("lrLaw" i)
           for (i=770;i<=809;i++) need("lrLaw" i)
           for (i=795;i<=802;i++) need("lmFoot" i)
           for (i=1;i<=6;i++) need("ljCompare" substr("IJKLMN",i,1))
           need("laSaturating"); need("luTransfer"); need("luAdvance")
       }' checked
)
