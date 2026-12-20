#!/usr/bin/env python3
"""Generator for FormLang/X64Placement.form. Concrete numeric facts are
proved by evaluating in binary N (nadd/nmul/nsub/shrK/lowK soundness)
and closing with neq_sound ... decide. Symbolic steps are hand terms."""
import sys
OUT = []
def emit(s): OUT.append(s)

def lit(n):
    if n == 0: return 'nz'
    bits = []
    while n: bits.append(n & 1); n >>= 1
    s = 'nz'
    for b in reversed(bits): s = f'(n{b} {s})'
    return s

class E:
    def __init__(s, nat, N, pf, v): s.nat, s.N, s.pf, s.v = nat, N, pf, v
# pf : Eq Nat nat (val N)
def Lit(name, v):  # name is an N constant
    return E(f'(val {name})', name, f'(eq_refl (val {name}))', v)
def Sm(nat, v):  # small Nat constant convertible to val lit
    return E(nat, lit(v), f'(eq_refl {nat})', v)
def P2(k, kv, nat=None):
    nat = nat or f'(pow2 {k})'
    return E(nat, f'(kp2 {k})', f'(@eq_symm Nat (val (kp2 {k})) {nat} (kp2_val {k}))', 1 << kv)
def Add(a, b):
    N = f'(nadd {a.N} {b.N})'; nat = f'(add {a.nat} {b.nat})'
    pf = f'(@eq_trans Nat {nat} (add (val {a.N}) (val {b.N})) (val {N}) (@cong_add {a.nat} (val {a.N}) {b.nat} (val {b.N}) {a.pf} {b.pf}) (@eq_symm Nat (val {N}) (add (val {a.N}) (val {b.N})) (nadd_sound {a.N} {b.N})))'
    return E(nat, N, pf, a.v + b.v)
def Mul(a, b):
    N = f'(nmul {a.N} {b.N})'; nat = f'(mul {a.nat} {b.nat})'
    pf = f'(@eq_trans Nat {nat} (mul (val {a.N}) (val {b.N})) (val {N}) (pl_cmul {a.nat} (val {a.N}) {b.nat} (val {b.N}) {a.pf} {b.pf}) (@eq_symm Nat (val {N}) (mul (val {a.N}) (val {b.N})) (nmul_sound {a.N} {b.N})))'
    return E(nat, N, pf, a.v * b.v)
def Sub(a, b):
    N = f'(nsub {a.N} {b.N})'; nat = f'(natSub {a.nat} {b.nat})'
    pf = f'(@eq_trans Nat {nat} (natSub (val {a.N}) (val {b.N})) (val {N}) (pl_csub {a.nat} (val {a.N}) {b.nat} (val {b.N}) {a.pf} {b.pf}) (@eq_symm Nat (val {N}) (natSub (val {a.N}) (val {b.N})) (nsub_sound {a.N} {b.N})))'
    return E(nat, N, pf, max(0, a.v - b.v))
def Div(a, k, kv, dnat=None):
    dnat = dnat or f'(pow2 {k})'
    N = f'(shrK {k} {a.N})'; nat = f'(natDiv {a.nat} {dnat})'
    mid = f'(natDiv (val {a.N}) {dnat})'
    p1 = f'(@eq_congr Nat Nat {a.nat} (val {a.N}) (fun (z : Nat) => natDiv z {dnat}) {a.pf})'
    p2 = f'(@eq_congr Nat Nat {dnat} (pow2 {k}) (fun (z : Nat) => natDiv (val {a.N}) z) (eq_refl {dnat}))'
    pf = f'(@eq_trans Nat {nat} {mid} (val {N}) {p1} (@eq_trans Nat {mid} (natDiv (val {a.N}) (pow2 {k})) (val {N}) {p2} (dm_div {k} {a.N})))'
    return E(nat, N, pf, a.v >> kv)
def Mod(a, k, kv, dnat=None):
    dnat = dnat or f'(pow2 {k})'
    N = f'(lowK {k} {a.N})'; nat = f'(natMod {a.nat} {dnat})'
    mid = f'(natMod (val {a.N}) {dnat})'
    p1 = f'(@eq_congr Nat Nat {a.nat} (val {a.N}) (fun (z : Nat) => natMod z {dnat}) {a.pf})'
    p2 = f'(@eq_congr Nat Nat {dnat} (pow2 {k}) (fun (z : Nat) => natMod (val {a.N}) z) (eq_refl {dnat}))'
    pf = f'(@eq_trans Nat {nat} {mid} (val {N}) {p1} (@eq_trans Nat {mid} (natMod (val {a.N}) (pow2 {k})) (val {N}) {p2} (dm_mod {k} {a.N})))'
    return E(nat, N, pf, a.v & ((1 << kv) - 1))
def Named(nat, e):  # nat is a definitional unfolding name for e
    return E(nat, e.N, e.pf, e.v)

def feq(e, v):
    """Eq Nat e.nat (val lit(v))"""
    assert e.v == v, (e.nat, e.v, v)
    L = lit(v)
    return f'(@eq_trans Nat {e.nat} (val {e.N}) (val {L}) {e.pf} (neq_sound {e.N} {L} decide))'
def fle(a, b):
    assert a.v <= b.v, (a.nat, b.nat, a.v, b.v)
    return f'(rw_le (val {a.N}) (val {b.N}) {a.nat} {b.nat} (@eq_symm Nat {a.nat} (val {a.N}) {a.pf}) (@eq_symm Nat {b.nat} (val {b.N}) {b.pf}) (pl_le {a.N} {b.N} decide))'
def flt(a, b):  # Lt a b = Le (succ a) b ; uses add a one
    assert a.v < b.v
    return fle(Add(a, Sm('one', 1)), b)

KB = Lit('KBASE', 1 << 47)
KP = P2('kn12', 12, 'kP')
T = {'ta': (259, 1, 'kb259'), 'tb': (269, 2, 'kb269')}
def root(t): r, s, n = T[t]; return E(f'(kroot {t})', n, f'(eq_refl (val {n}))', r)
def slot(t): r, s, n = T[t]; return E(f'(slot {t})', lit(s), f'(eq_refl {"one" if s == 1 else "two"})', s)
def dataVA(t): return Named(f'(dataVA {t})', Add(Lit('kb200000', 0x200000), Mul(slot(t), KP)))
def dataPA(t): return Named(f'(dataPA {t})', Mul(Add(root(t), Sm('four', 4)), KP))
def fileBase(t): return Named(f'(fileBase {t})', Add(P2('kn13', 13), Mul(Sub(Add(root(t), Sm('four', 4)), Lit('kb257', 257)), KP)))
U8 = Sm('u8', 8); U24 = Sm('u24', 24)
def cursor(t): return Named(f'(cursor {t})', Div(Add(dataVA(t), U24), 'three', 3, 'u8'))
def base(t): return Named(f'(base {t})', Add(Div(KB, 'three', 3, 'u8'), cursor(t)))
SP = Named('sp', Add(KB, Sub(Lit('kb205000', 0x205000), U8)))
N48 = Sm('n48', 48)

def L(v): return lit(v)
emit('''import KBootPagesExact
import X64AbiW

# Port of FormLang/Backend/X64Placement.lean (paired formboot placement for
# pro 0). Lean's Nat numerals are kept as Lean writes them where small and as
# val of binary literals otherwise (KBootPagesExact convention); concrete
# facts are evaluated in binary N and closed by neq_sound/xle_val. Lean's
# `frame sp` is X64AbiW's wframe, `Win (wEnv 0 x)` is
# Win u64 KBASE zero (wframe (val (xr x RSP))), X86.W is pow2 u64.
# PROVED (Lean statements): patch_offsets saved stack frame_bytes scaled
# word_bytes span raw_fails view payload_word stack_word read_bound isaMem.
# RESTATED: memory. Lean's hm is function equality x.m.mem = view on Nat
# keys; Form's machine memory is N -> N, so hm is pointwise over N keys and
# conclusion 1 is in FMem shape (forall p, val p = 0 + 8a - KBASE -> ...).
# PROVED (Lean statements, X64PlacementWalk): data_walk stack_walk separated.
# page is private in Lean; replaced by walk_t (generic over the level-3 leaf's
# permit/pfn facts, instantiated by pl_ld/pl_ls). Not exported, no port needed.

def kb205000 : N := ''' + L(0x205000) + '''
def kb204fc8 : N := ''' + L(0x204fc8) + '''
def kb204000 : N := ''' + L(0x204000) + '''
def kb8000 : N := ''' + L(0x8000) + '''
def kb12000 : N := ''' + L(0x12000) + '''
def kb2029 : N := ''' + L(2029) + '''
def kb2046 : N := ''' + L(2046) + '''
def kb256 : N := ''' + L(256) + '''
def kb48 : N := ''' + L(48) + '''

theorem pl_le (a b : N) (h : Holds (xle a b)) : Le (val a) (val b) :=
  @eq_subst Bit (xle a b) (leb (val a) (val b)) Holds (xle_val a b) h
theorem pl_cmul (a c b d : Nat) (e1 : Eq Nat a c) (e2 : Eq Nat b d) : Eq Nat (mul a b) (mul c d) :=
  @eq_trans Nat (mul a b) (mul c b) (mul c d) (@eq_congr Nat Nat a c (fun (z : Nat) => mul z b) e1) (@eq_congr Nat Nat b d (fun (z : Nat) => mul c z) e2)
theorem pl_csub (a c b d : Nat) (e1 : Eq Nat a c) (e2 : Eq Nat b d) : Eq Nat (natSub a b) (natSub c d) :=
  @eq_trans Nat (natSub a b) (natSub c b) (natSub c d) (@eq_congr Nat Nat a c (fun (z : Nat) => natSub z b) e1) (@eq_congr Nat Nat b d (fun (z : Nat) => natSub c z) e2)

def dataVA : Tenant -> Nat := fun (t : Tenant) => add (val kb200000) (mul (slot t) kP)
def dataPA : Tenant -> Nat := fun (t : Tenant) => mul (add (kroot t) four) kP
def fileBase : Tenant -> Nat := fun (t : Tenant) => add (pow2 kn13) (mul (natSub (add (kroot t) four) (val kb257)) kP)
''')
emit(f'''theorem patch_offsets : And (Eq Nat (fileBase ta) (val kb8000)) (Eq Nat (fileBase tb) (val kb12000)) :=
  @and_intro (Eq Nat (fileBase ta) (val kb8000)) (Eq Nat (fileBase tb) (val kb12000)) {feq(fileBase('ta'),0x8000)} {feq(fileBase('tb'),0x12000)}
''')
exec(open(__file__.replace('.py','-2.py')).read())
import os
_d = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'FormLang')
# Leaf: the literals and defs (dataVA dataPA fileBase layout) that light
# importers such as KPagesWordBlock need, without X64Placement's proofs.
# kb8000/kb12000 stay in X64Placement: check-ported-leaves mutates kb8000 there.
_LEAF = ('kb205000', 'kb204fc8', 'kb204000', 'kb2029', 'kb2046', 'kb256', 'kb48', 'dataVA', 'dataPA', 'fileBase', 'layout')
_head, _leaf, _take = [], [], False
for _l in '\n'.join(OUT[:SPLIT]).split('\n'):
    if _l.startswith(('def ', 'theorem ', '#', 'import ')) or _l == '':
        _take = _l.startswith('def ') and _l.split()[1] in _LEAF
    (_leaf if _take else _head).append(_l)
_head = ['import X64PlacementLayout' if _l == 'import KBootPagesExact' else _l for _l in _head]
open(os.path.join(_d, 'X64PlacementLayout.form'),'w').write('import KBootPagesExact\n\n# Leaf of X64Placement (generated by scripts/gen-x64placement.py): literals,\n# dataVA, dataPA, fileBase and layout, for importers that do not need the\n# X64Placement proofs. Definitions only, nothing to prove. Instance: layout itself.\n\n'+'\n'.join(_leaf)+'\n')
open(os.path.join(_d, 'X64Placement.form'),'w').write('\n'.join(_head)+'\n')
open(os.path.join(_d, 'X64PlacementWalk.form'),'w').write('import X64Placement\n\n# Page-walk half of the X64Placement port (split for the 128 KiB source limit).\n# See X64Placement.form for the PROVED/OPEN header.\n\n'+'\n'.join(OUT[SPLIT:])+'\n')
