#!/usr/bin/env bash
# Model and differential gate. No automatic tool installation or skipped probes.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/m4.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
lake build FormLang FormLang.Sys.TsoRepair
for root in Tso TsoModel TsoControl TsoControlFence TsoControlFenceTest TsoSC TsoControlProjection TsoRust TsoFence TsoSys ByteNat ByteMach ByteCopy ByteZero X64Isa NatDivMod SysIsa NatCompiler NatExec NatKScrub TsoRepair X86 X64 X64EncG X64EncH X86Ex X64Proof X64AbiB TsoIpi TsoAlloc TsoPool TsoDebt; do
  ./form --check "FormLang/$root.form" >/dev/null
done
# Mutant: ld opcode 8B -> 8A must be rejected.
sed 's/(fun (rd ra : N) => brok (memB (bscons (n1 (n1 (n0 (n1 (n0 (n0 (n0 (n1 nz)))))))) bsnil) rd ra))/(fun (rd ra : N) => brok (memB (bscons (n0 (n1 (n0 (n1 (n0 (n0 (n0 (n1 nz)))))))) bsnil) rd ra))/' FormLang/X64.form > FormLang/ZzM4X64Mut.form
trap 'rm -rf -- "$work" FormLang/ZzM4X64Mut.form FormLang/ZzM4RepMut.form FormLang/ZzM4EncRMut.form FormLang/ZzM4IpiMut.form FormLang/ZzM4RetMut.form' EXIT
cmp -s FormLang/X64.form FormLang/ZzM4X64Mut.form && { echo "X64 mutant sed did not apply" >&2; exit 1; }
if ./form --check FormLang/ZzM4X64Mut.form >"$work/x64mut" 2>&1; then echo "X64 mutant accepted" >&2; exit 1; fi
grep -q enc_ld "$work/x64mut"
rm -f FormLang/ZzM4X64Mut.form
# Mutant: TsoRepair must keep the fence before a not-permitted load.
python3 - <<'PY'
s = open("FormLang/TsoRepair.form").read()
old = "(ocons (basic fence) (ocons (basic (ld rd ra)) (go mclean))))"
assert s.count(old) == 1
open("FormLang/ZzM4RepMut.form", "w").write(s.replace(old, "(ocons (basic (ld rd ra)) (go mclean)))"))
PY
if ./form --check FormLang/ZzM4RepMut.form >"$work/repmut" 2>&1; then echo "TsoRepair mutant accepted" >&2; exit 1; fi
grep -q insert_spec "$work/repmut"
rm -f FormLang/ZzM4RepMut.form
sed 's/(n0 (n0 (n0 (n0 (n0 (n0 (n1 nz)))))))/(n1 (n0 (n0 (n0 (n0 (n0 (n1 nz)))))))/g' FormLang/X64EncR.form > FormLang/ZzM4EncRMut.form
cmp -s FormLang/X64EncR.form FormLang/ZzM4EncRMut.form && { echo "X64EncR mutant sed did not apply" >&2; exit 1; }
if ./form --check FormLang/ZzM4EncRMut.form >"$work/encrmut" 2>&1; then echo "X64EncR mutant accepted" >&2; exit 1; fi
grep -q "rex_canon" "$work/encrmut" || { echo "X64EncR mutant rejected for wrong reason" >&2; cat "$work/encrmut" >&2; exit 1; }
rm -f FormLang/ZzM4EncRMut.form
sed 's/(nmin_le_l cap (add t k))/(nmin_le_r cap (add t k))/' FormLang/TsoIpi.form > FormLang/ZzM4IpiMut.form
cmp -s FormLang/TsoIpi.form FormLang/ZzM4IpiMut.form && { echo "TsoIpi mutant sed did not apply" >&2; exit 1; }
if ./form --check FormLang/ZzM4IpiMut.form >"$work/ipimut" 2>&1; then echo "TsoIpi mutant accepted" >&2; exit 1; fi
rm -f FormLang/ZzM4IpiMut.form
sed '/^  (brok (bscons (n1 (n1 (n0 (n0 (n0 (n0 (n1 (n1 nz)))))))) bsnil))/s/(n1 (n1 (n0 (n0/(n0 (n1 (n0 (n0/' FormLang/X64.form > FormLang/ZzM4RetMut.form
cmp -s FormLang/X64.form FormLang/ZzM4RetMut.form && { echo "xret mutant sed did not apply" >&2; exit 1; }
if ./form --check FormLang/ZzM4RetMut.form >"$work/retmut" 2>&1; then echo "xret mutant accepted" >&2; exit 1; fi
grep -q "enc_ret failed type checking" "$work/retmut" || { echo "xret mutant rejected for wrong reason" >&2; cat "$work/retmut" >&2; exit 1; }
rm -f FormLang/ZzM4RetMut.form
# X64Proof mutants run on a private copy of FormLang so imports see the mutated file.
mut() { # $1 file, $2 sed expr, $3 root, $4 expected decl
  rm -rf "$work/m"; mkdir "$work/m"; cp -r FormLang form "$work/m/"
  sed -i "$2" "$work/m/$1"
  cmp -s "$1" "$work/m/$1" && { echo "mutant on $1 did not apply" >&2; exit 1; }
  if (cd "$work/m" && ./form --check "$3") >"$work/mlog" 2>&1; then echo "mutant on $1 accepted" >&2; exit 1; fi
  grep -q "declaration $4 failed type checking" "$work/mlog" || { echo "mutant on $1 rejected for wrong reason" >&2; cat "$work/mlog" >&2; exit 1; }
}
mut FormLang/X64.form 's/xlrok (x1 (xjmp o))))/xlrok (x1 xmfence)))/' FormLang/X64Proof.form lowerI_jmp
[ "$(grep -c '(oxsome xret) :=$' FormLang/X64Proof.form)" = 1 ] || { echo "ret_at mutant anchor not unique" >&2; exit 1; }
mut FormLang/X64Proof.form 's/(oxsome xret) :=$/(oxsome xmfence) :=/' FormLang/X64Proof.form ret_at
mut FormLang/TsoAlloc.form 's/(succ n) zero/n zero/' FormLang/TsoAlloc.form carve_tbl
mut FormLang/TsoPool.form 's/  Rq s (withI (writeP s c zero zero) (aput Bit (pins s) c no))/  Rq s (withI (writeP s c zero zero) (pins s))/' FormLang/TsoPool.form pstep_drop
mut FormLang/TsoDebt.form 's/  pick Heap (beq (m one) zero) (bump (bump (bump m two) three) (add four (slot cpu)))/  pick Heap (beq (m one) zero) (bump (bump m two) (add four (slot cpu)))/' FormLang/TsoDebt.form charge_replay
rm -rf "$work/m"
lake env lean scripts/X64TsoCfg.lean
lake env lean scripts/X64GuardTrace.lean
for test in X64TsoCfgGp{,Fence,Alloc}; do
    lake env lean "scripts/$test.lean"
done
lake env lean --run scripts/X64TsoGpAuthority.lean
lake env lean --run scripts/X64TsoCfgGpBytes.lean "$work/gp-loop"
objdump -D -b binary -m i386:x86-64 -Mintel --no-show-raw-insn "$work/gp-loop" |
    awk '/^[[:space:]]*[0-9a-f]+:/ { $1=$1; print }' > "$work/gp.dis"
diff -u - "$work/gp.dis" <<'ASM'
0: jmp 0x5
5: lea r14,[r15+rsi*8]
9: mov QWORD PTR [r14],rdi
c: mfence
f: lea r14,[r15+rsi*8]
13: mov rdx,QWORD PTR [r14]
16: jmp 0x1b
1b: test rdx,rdx
1e: je 0x0
ASM
echo 'M4 allocated GP: two scaled LEAs, 64-bit store and load, MFENCE and signed back edge'
lake env lean Audit.lean > "$work/audit" || { cat "$work/audit"; exit 1; }
lake env lean --run scripts/M4Repair.lean "$work" > "$work/repair-audit" || { cat "$work/repair-audit"; exit 1; }
# Both programs already print every requested root. Check each list in full,
# not just the M4 suffix or the first result for a duplicated root.
python3 - "$work/audit" "$work/repair-audit" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys


ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# Lean may wrap dependency lists. Names can end in one or more apostrophes.
REPORT = re.compile(r"^'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", re.M)


def check(source, log):
    expected = Counter(re.findall(r'^#print axioms (\S+)', source, re.M))
    if not expected:
        raise ValueError('empty axiom audit')
    seen = Counter()
    for name, deps in REPORT.findall(log):
        if deps and set(re.split(r',\s*', deps)) - ALLOWED:
            raise ValueError(f'unexpected axiom: {name}: {deps}')
        seen[name] += 1
    if seen != expected:
        raise ValueError(f'axiom reports differ: missing {expected-seen}, extra {seen-expected}')
    return sum(seen.values())


source = Path('Audit.lean').read_text()
section = source.split('-- M4:', 1)[1]
if not re.search(r'^#print axioms ', section, re.M):
    raise SystemExit('empty M4 audit')
for name, text, path in [('Audit.lean', source, sys.argv[1]),
                         ('M4Repair.lean', Path('scripts/M4Repair.lean').read_text(), sys.argv[2])]:
    count = check(text, Path(path).read_text())
    print(f'{name}: {count} declarations checked for nonstandard axioms')
PY
for sample in hazard alias clobber explicit twice; do
    objdump -D -b binary -m i386:x86-64 --no-show-raw-insn "$work/$sample" > "$work/dis"
    ops=$(awk '/^[[:space:]]*[0-9a-f]+:/ {print $2}' "$work/dis" | paste -sd ' ')
    case "$sample" in
        hazard) expected='lea mov mfence lea mov' ;;
        alias) expected='lea mov lea mov' ;;
        clobber) expected='lea mov movabs mfence lea mov' ;;
        explicit) expected='movabs movabs movabs lea mov mfence lea mov' ;;
        twice) expected='lea mov lea mov lea mov lea mov mfence lea mov lea mov lea mov lea mov' ;;
    esac
    [[ $ops == "$expected" ]] || { cat "$work/dis"; exit 1; }
    echo "M4 compiled Sys $sample: $ops"
done
python3 scripts/check-tso-rust.py
python3 scripts/tso-herd.py
bash scripts/x64-dec.sh "$work/decoder"
