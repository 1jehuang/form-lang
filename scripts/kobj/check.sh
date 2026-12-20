#!/usr/bin/env bash
# Form-only gate for the KClone/KStore/KPacket/KOwnedMap object images.
# No lake: statements, image proofs and the reference .bin files are Form.
set -euo pipefail
cd "$(dirname "$0")/../.."
for m in KObjGP KCloneStmt KClone KStore KPacket KOwnedMap KOwnedMapSafe KOwnedMapGuard KFork KSnapshot KStoreStmt KPacketStmt KOwnedMapStmt KCloneEmit KStoreEmit KPacketEmit KOwnedMapEmit; do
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
# KClone.form is generated, and must match its generator.
python3 -B scripts/kobj/kclonegen.py "$mut/KClone.gen"
cmp -s "$mut/KClone.gen" FormLang/KClone.form || { echo 'KClone.form is stale: rerun scripts/kobj/kclonegen.py FormLang/KClone.form' >&2; exit 1; }
python3 -B scripts/kobj/kstoregen.py "$mut/KStore.gen"
cmp -s "$mut/KStore.gen" FormLang/KStore.form || { echo 'KStore.form is stale' >&2; exit 1; }
python3 -B scripts/kobj/kpacketgen.py "$mut/KPacket.gen"
cmp -s "$mut/KPacket.gen" FormLang/KPacket.form || { echo 'KPacket.form is stale' >&2; exit 1; }
python3 -B scripts/kobj/kownedmapgen.py "$mut/KOM.gen" "$mut/KOMS.gen" "$mut/KOMG.gen"
cmp -s "$mut/KOM.gen" FormLang/KOwnedMap.form && cmp -s "$mut/KOMS.gen" FormLang/KOwnedMapSafe.form && cmp -s "$mut/KOMG.gen" FormLang/KOwnedMapGuard.form || { echo 'KOwnedMap*.form is stale' >&2; exit 1; }
# A CODE mutant (the min(de-src, se-dst) disjointness check reads r4 instead
# of r5) must break the clone_spec proof chain.
rm -f -- "$mut"/*.form
cp FormLang/*.form "$mut/"
from='(sbasic (isub five three five)))))))))))))'
grep -Fq "$from" "$mut/KCloneStmt.form"
python3 - "$mut/KCloneStmt.form" "$from" <<'PY'
import sys
p, f = sys.argv[1], sys.argv[2]
s = open(p).read()
open(p, 'w').write(s.replace(f, f.replace('isub five three five', 'isub five three four')))
PY
if ./form --check "$mut/KClone.form" >"$mut/log" 2>&1; then echo 'mutant accepted: KCloneStmt min check' >&2; exit 1; fi
grep -q "failed type checking" "$mut/log" || { cat "$mut/log" >&2; exit 1; }
# A KStore CODE mutant (address offset read from r2 instead of r1) must break
# the KStore proofs.
rm -f -- "$mut"/*.form
cp FormLang/*.form "$mut/"
from='(sbasic (iadd kc18 kc18 one))'
[[ $(grep -Fc "$from" "$mut/KStoreStmt.form") == 1 ]]
python3 - "$mut/KStoreStmt.form" "$from" <<'PY'
import sys
p, f = sys.argv[1], sys.argv[2]
s = open(p).read()
open(p, 'w').write(s.replace(f, f.replace('kc18 one', 'kc18 two')))
PY
if ./form --check "$mut/KStore.form" >"$mut/log" 2>&1; then echo 'mutant accepted: KStoreStmt address' >&2; exit 1; fi
grep -q "failed type checking" "$mut/log" || { cat "$mut/log" >&2; exit 1; }
# A KOwnedMap CODE mutant (virtual index bound 3 -> 4) must break the proofs.
rm -f -- "$mut"/*.form
cp FormLang/*.form "$mut/"
from='(li kc17 three)'
[[ $(grep -Fc "$from" "$mut/KOwnedMapStmt.form") == 1 ]]
sed -i 's/(li kc17 three)/(li kc17 four)/' "$mut/KOwnedMapStmt.form"
if ./form --check "$mut/KOwnedMap.form" >"$mut/log" 2>&1; then echo 'mutant accepted: KOwnedMapStmt index bound' >&2; exit 1; fi
grep -q "failed type checking" "$mut/log" || { cat "$mut/log" >&2; exit 1; }
# A KOwnedMap guard mutant (the epoch load reads r19 instead of the epoch
# address r21) must break kom_guarded's chain.
rm -f -- "$mut"/*.form
cp FormLang/*.form "$mut/"
from='(ld kc17 kc21)'
[[ $(grep -Fc "$from" "$mut/KOwnedMapStmt.form") == 1 ]]
sed -i 's/(ld kc17 kc21)/(ld kc17 kc19)/' "$mut/KOwnedMapStmt.form"
if ./form --check "$mut/KOwnedMapGuard.form" >"$mut/log" 2>&1; then echo 'mutant accepted: KOwnedMapStmt epoch load' >&2; exit 1; fi
grep -q "failed type checking" "$mut/log" || { cat "$mut/log" >&2; exit 1; }
# A KFork CODE mutant (alloc stores the length r19 instead of the bumped
# heap pointer r20) must break forkProg_ok and fork_agreement.
rm -f -- "$mut"/*.form
cp FormLang/*.form "$mut/"
[[ $(grep -c '^def tAllocChk .*(st g17 g20)' "$mut/KFork.form") == 1 ]]
sed -i '/^def tAllocChk /s/(st g17 g20)/(st g17 g19)/' "$mut/KFork.form"
if ./form --check "$mut/KFork.form" >"$mut/log" 2>&1; then echo 'mutant accepted: KFork alloc store' >&2; exit 1; fi
grep -q "failed type checking" "$mut/log" || { cat "$mut/log" >&2; exit 1; }
# A KSnapshot disjointness mutant (second case weakened to s <= b, which
# allows overlap) must break freeze_thaw.
rm -f -- "$mut"/*.form
cp FormLang/*.form "$mut/"
[[ $(grep -c '^def ksDisj .*(Le (add s n) b)' "$mut/KSnapshot.form") == 1 ]]
sed -i '/^def ksDisj /s/(Le (add s n) b)/(Le s b)/' "$mut/KSnapshot.form"
if ./form --check "$mut/KSnapshot.form" >"$mut/log" 2>&1; then echo 'mutant accepted: KSnapshot disjointness' >&2; exit 1; fi
grep -q "failed type checking" "$mut/log" || { cat "$mut/log" >&2; exit 1; }
if [[ $# -ge 1 ]]; then
  python3 -B scripts/kobj/reference.py "$1"
fi
echo 'KObj Form images and KClone contract checked, table and code mutants rejected'
