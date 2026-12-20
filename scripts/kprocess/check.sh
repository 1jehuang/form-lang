#!/usr/bin/env bash
# Boot the actual generated objects using the existing two-job monitor.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-process.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Sys.KOwnedMap FormLang.Sys.KPartition FormLang.Backend.X64ServiceWire FormLang.Sys.KSerial FormLang.Sys.KJournal FormLang.Sys.KProcess FormLang.Sys.KBootQuota FormLang.Sys.KClone FormLang.Sys.KPacket FormLang.Sys.KStore FormLang.Backend.X64Reference FormLang.Backend.X64DispatchPlans >/dev/null
lake env lean scripts/kprocess/Audit.lean
python3 -B scripts/kernel/objects.py "$d" Dispatch
# Form: KProcess statements and their proved reference images (kpEmit_sound,
# kpEmit_ready). A wrong template word must break the image proof.
./form --check FormLang/KProcessEmit.form >/dev/null
mut=$d/mutant
mkdir "$mut"
cp FormLang/*.form "$mut/"
from='^\(def kpWes0_0 : WEL := (wcons (wk kpC0) (wcons (wk kpC16) (wcons (wk kpC\)85)'
grep -q "$from" "$mut/KProcessEmit.form"
sed -i "s/$from/\186)/" "$mut/KProcessEmit.form"
if ./form --check "$mut/KProcessEmit.form" >"$mut/log" 2>&1; then echo 'mutant accepted' >&2; exit 1; fi
grep -Fq 'declaration kpimg_g failed type checking' "$mut/log"
rm -rf -- "$mut"
# Form: Lean process_spec for stage/exit/reap (KProcess.form). Reap must
# deliver the status at word 61: retargeting it to 62 breaks kp_act_reap.
./form --check FormLang/KProcess.form >/dev/null
# Form: Lean initial/preserve/history/reuse (KProcessValid.form).
./form --check FormLang/KProcessValid.form >/dev/null
# Form: Lean links/dispatch (KProcessDispatch.form).
./form --check FormLang/KProcessDispatch.form >/dev/null
mkdir "$mut"
cp FormLang/*.form "$mut/"
from='(li (add ten seven) (add (mul ten six) one))'
grep -Fq "$from" "$mut/KProcessStmt.form"
sed -i 's/(li (add ten seven) (add (mul ten six) one))/(li (add ten seven) (add (mul ten six) two))/' "$mut/KProcessStmt.form"
if ./form --check "$mut/KProcess.form" >"$mut/log" 2>&1; then echo 'mutant accepted' >&2; exit 1; fi
grep -Fq 'declaration kp_act_reap failed type checking' "$mut/log"
rm -rf -- "$mut"
# Finish must copy the full eight-word image: a seven-word copy breaks it.
mkdir "$mut"
cp FormLang/*.form "$mut/"
grep -Fq '(kpB (li two eight))' "$mut/KProcessStmt.form"
sed -i 's/(kpB (li two eight))/(kpB (li two seven))/' "$mut/KProcessStmt.form"
if ./form --check "$mut/KProcess.form" >"$mut/log" 2>&1; then echo 'mutant accepted' >&2; exit 1; fi
grep -Fq 'declaration kp_fin_fwd failed type checking' "$mut/log"
rm -rf -- "$mut"
# links/dispatch: moving CUR onto the mailbox word 61 breaks kp_links.
mkdir "$mut"
cp FormLang/*.form "$mut/"
grep -Fq 'def CUR : Nat := add (mul ten six) zero' "$mut/TenantTable.form"
sed -i 's/def CUR : Nat := add (mul ten six) zero/def CUR : Nat := add (mul ten six) one/' "$mut/TenantTable.form"
if ./form --check "$mut/KProcessDispatch.form" >"$mut/log" 2>&1; then echo 'mutant accepted' >&2; exit 1; fi
grep -Fq 'declaration kp_links failed type checking' "$mut/log"
rm -rf -- "$mut"
# Form: Lean KJournal (KJournal.form), crash-atomic journaled KStore write.
./form --check FormLang/KJournal.form >/dev/null
# Swapping the replay store operands (mem[payload] := addr) breaks kj_spec_replay.
mkdir "$mut"
cp FormLang/*.form "$mut/"
grep -Fq '(sbasic (st kc19 kj21))' "$mut/KJournal.form"
sed -i 's/(sbasic (st kc19 kj21))/(sbasic (st kj21 kc19))/g' "$mut/KJournal.form"
if ./form --check "$mut/KJournal.form" >"$mut/log" 2>&1; then echo 'mutant accepted' >&2; exit 1; fi
grep -Fq 'declaration kj_spec_replay failed type checking' "$mut/log"
rm -rf -- "$mut"
# Form: Lean KPartition (KPartition.form), two isolated receive partitions.
./form --check FormLang/KPartition.form >/dev/null
# Collapsing the layout (both lanes -> tenant tA) breaks kq_ingress.
mkdir "$mut"
cp FormLang/*.form "$mut/"
grep -Fq '=> pick Nat i tB tA' "$mut/KPartition.form"
sed -i 's/=> pick Nat i tB tA/=> pick Nat i tA tA/' "$mut/KPartition.form"
if ./form --check "$mut/KPartition.form" >"$mut/log" 2>&1; then echo 'mutant accepted' >&2; exit 1; fi
grep -Fq 'declaration kq_ingress failed type checking' "$mut/log"
rm -rf -- "$mut"
# Legacy Lean cross-check, OPEN in Form: every relocatable (.o). All twelve
# .bin images (proc_* here, the rest from scripts/kobj) must equal the
# Form-evaluated ones byte for byte and are then replaced by them.
lake env lean --run scripts/kprocess/Emit.lean "$d/reference"
mkdir "$d/form-ref"
python3 -B scripts/kprocess/reference.py "$d/form-ref"
bash scripts/kobj/check.sh >/dev/null
python3 -B scripts/kobj/reference.py "$d/form-ref"
for bin in "$d"/form-ref/*.bin; do cmp "$bin" "$d/reference/${bin##*/}"; done
mv "$d"/form-ref/*.bin "$d/reference/"
python3 -B scripts/kprocess/objects.py "$d"
scripts/kserial/build.sh "$d" tx
cp scripts/kprocess/fixture.inc "$d/"
cd "$d"
as --64 --defsym CLONE_FIXTURE=1 -I "$root/scripts/formboot" -o boot.o "$root/scripts/formboot/boot.S"
# Keep the standard page layout and user entry bounds, but link these Form
# routines in supervisor text. Do not touch the pinned paired service ELF.
sed -e '/ASSERT(DEFINED(form_invoke)/c\    ASSERT(user_entry == 2M, "user entry")\n    ASSERT(dataA == 0x107000 \&\& dataB == 0x111000, "grant aliases")\n    ASSERT(ADDR(.admission) + SIZEOF(.admission) <= 0x180000, "storage overlaps")' "$root/scripts/formboot/kernel.ld" > kernel.ld
ld -r -o kadmission_process.o clone_arena.o store_parent.o store_child.o send_child.o proc_{exit,finish,ready,reap,stage}.o frame_{child,drop,parent}.o
ld -m elf_x86_64 -z max-page-size=4096 -T kernel.ld -o kernel boot.o dispatch.o kadmission_process.o
objcopy -O elf32-i386 kernel boot.elf
printf 'F\nP\nW\nB\nA\nFORM BOOT DONE\n' >expected
runner=("$root/scripts/serverless/isolation.py")
case ${1:-tcg} in
    tcg) ;;
    kvm) runner=("$root/scripts/serverless/kvm_accept.py" --fixture) ;;
    *) exit 2 ;;
esac
status=0
timeout 15 python3 "${runner[@]}" boot.elf >serial || status=$?
if [[ $status != 33 ]] || ! cmp expected serial; then cat serial; echo "unexpected exit $status" >&2; exit 1; fi
echo "PASS (${1:-tcg}): staged clone, isolated stores, packet, wait, exit, reap and stale PID rejection"
