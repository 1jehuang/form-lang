#!/usr/bin/env bash
# Form-only gate for the KClone/KStore/KPacket/KOwnedMap object images.
# No lake: statements, image proofs and the reference .bin files are Form.
set -euo pipefail
cd "$(dirname "$0")/../.."
for m in KCloneStmt KStoreStmt KPacketStmt KOwnedMapStmt KCloneEmit KStoreEmit KPacketEmit KOwnedMapEmit; do
  ./form --check "FormLang/$m.form" >/dev/null
done
# A DATA mutant (one wrong word in each reference table) must break the
# image proof at the named declaration by a type mismatch.
mut=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kobj.XXXXXXXX")
trap 'rm -rf -- "$mut"' EXIT
for spec in KCloneEmit:kce_img_clone:kceW_clone_0:kce KStoreEmit:kse_img_w:kseW_w_0:kse \
            KPacketEmit:kpe_img_t:kpeW_t_0:kpe KOwnedMapEmit:kme_img_p:kmeW_p_0:kme; do
  IFS=: read -r file decl table pre <<<"$spec"
  rm -f -- "$mut"/*.form
  cp FormLang/*.form "$mut/"
  from="^def $table : WEL := (wcons (wk ${pre}C0)"
  grep -q "$from" "$mut/$file.form"
  sed -i "s/$from/def $table : WEL := (wcons (wk ${pre}C1)/" "$mut/$file.form"
  if ./form --check "$mut/$file.form" >"$mut/log" 2>&1; then echo "mutant accepted: $file" >&2; exit 1; fi
  grep -Fq "declaration $decl failed type checking" "$mut/log" || { cat "$mut/log" >&2; exit 1; }
done
if [[ $# -ge 1 ]]; then
  python3 -B scripts/kobj/reference.py "$1"
fi
echo 'KObj Form images checked, table mutants rejected'
