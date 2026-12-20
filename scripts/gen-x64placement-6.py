PM = lambda e: (f'(Eq Nat (natMod {e} (pow2 one)) one)', f'(Eq Nat (natMod (natDiv {e} (pow2 two)) (pow2 one)) one)',
                f'(Eq Access k awrite -> Eq Nat (natMod (natDiv {e} (pow2 one)) (pow2 one)) one)', f'(Eq Access k afetch -> Eq Nat (natDiv {e} (pow2 kn63)) zero)')
def mkperm(e, c0, c2, c1, c63):
    a, b, c, d = PM(e)
    return f'(@and_intro {a} (And {b} (And {c} {d})) {c0} (@and_intro {b} (And {c} {d}) {c2} (@and_intro {c} {d} {c1} {c63})))'
VX = '(val X)'
c0 = f'(@eq_trans Nat (natMod {VX} (pow2 one)) (val (lowK one X)) one (dm_mod one X) (beq_sound (val (lowK one X)) one d0))'
c2 = f'(@eq_trans Nat (natMod (natDiv {VX} (pow2 two)) (pow2 one)) (val (lowK one (shrK two X))) one (dm2 two one X) (beq_sound (val (lowK one (shrK two X))) one d2))'
c1 = f'(fun (hk : Eq Access k awrite) => @eq_trans Nat (natMod (natDiv {VX} (pow2 one)) (pow2 one)) (val (lowK one (shrK one X))) one (dm2 one one X) (beq_sound (val (lowK one (shrK one X))) one d1))'
c63 = f'(fun (hk : Eq Access k afetch) => @eq_trans Nat (natDiv {VX} (pow2 kn63)) (val (shrK kn63 X)) zero (dm_div kn63 X) (beq_sound (val (shrK kn63 X)) zero d63))'
c63n = f'(fun (hk : Eq Access k afetch) => nf hk (Eq Nat (natDiv {VX} (pow2 kn63)) zero))'
D012 = '(d0 : Holds (beq (val (lowK one X)) one)) (d2 : Holds (beq (val (lowK one (shrK two X))) one)) (d1 : Holds (beq (val (lowK one (shrK one X))) one))'
NF = '(Not (Eq Access k afetch))'
emit(f'''theorem perm_all (k : Access) (X : N) {D012} (d63 : Holds (beq (val (shrK kn63 X)) zero)) : permit k {VX} :=
  {mkperm(VX, c0, c2, c1, c63)}
theorem perm_leaf (k : Access) (X : N) {D012} (d63 : Holds (beq (val (shrK kn63 X)) one)) : Iff (permit k {VX}) {NF} :=
  @and_intro (permit k {VX} -> {NF}) ({NF} -> permit k {VX})
    (fun (hp : permit k {VX}) (hk : Eq Access k afetch) => succ_ne_zero zero Falsity
      (@eq_trans Nat one (val (shrK kn63 X)) zero (@eq_symm Nat (val (shrK kn63 X)) one (beq_sound (val (shrK kn63 X)) one d63))
        (@eq_trans Nat (val (shrK kn63 X)) (natDiv {VX} (pow2 kn63)) zero (@eq_symm Nat (natDiv {VX} (pow2 kn63)) (val (shrK kn63 X)) (dm_div kn63 X)) (pm_f k {VX} hp hk))))
    (fun (nf : {NF}) => {mkperm(VX, c0, c2, c1, c63n)})
''')
ONE = Sm('one', 1); SEV = Sm('seven', 7)
def tab(t, j): return Add(Mul(Add(root(t), Sm(['zero','one','two','three','four','five'][j], j)), KP), SEV)
def leaf(t, j): return Add(P2('kn63', 63), tab(t, j))
LV = {0: ('zero', 'zero'), 1: ('one', 'zero'), 2: ('two', 'one')}
for L in (0, 1, 2):
    lv, ix = LV[L]
    ex = f'(expected t {lv} {ix})'; R = f'(add (kroot t) {["one","two","three"][L]})'
    PA = f'(forall (k : Access), permit k {ex})'; PF = f'(Eq Nat (pfn {ex}) {R})'; NB = f'(Not (big {ex}))'
    stmt = f'And {PA} (And {PF} {NB})'
    def pf(t, L=L, lv=lv, ix=ix, R=R):
        E = tab(t, L + 1); X = lit(E.v); exn = f'(expected {t} {lv} {ix})'; Rt = R.replace(' t)', f' {t})')
        h = feq(E, E.v)
        h = f'(@eq_trans Nat {exn} {E.nat} (val {X}) (eq_refl {exn}) {h})'
        pa = f'(fun (k : Access) => @eq_subst Nat (val {X}) {exn} (permit k) (@eq_symm Nat {exn} (val {X}) {h}) (perm_all k {X} decide decide decide decide))'
        lt = f'(leaf_tab {exn} {X} {h} {Rt} decide kno_same)'
        return f'(@and_intro (forall (k : Access), permit k {exn}) (And (Eq Nat (pfn {exn}) {Rt}) (Not (big {exn}))) {pa} {lt})'
    tcase(f'pl_e{L}', stmt, pf)
for nm, ix, j, R in (('pl_ld', '(slot t)', 4, 'four'), ('pl_ls', 'four', 5, 'five')):
    ex = f'(expected t three {ix})'
    stmt = f'And (forall (k : Access), Iff (permit k {ex}) {NF}) (Eq Nat (pfn {ex}) (add (kroot t) {R}))'
    def pf(t, ix=ix, j=j, R=R):
        E = leaf(t, j); X = lit(E.v); exn = f'(expected {t} three {ix.replace(" t)", f" {t})")})'
        h = f'(@eq_trans Nat {exn} {E.nat} (val {X}) (eq_refl {exn}) {feq(E, E.v)})'
        pi = f'(fun (k : Access) => pl_iff_ent (permit k) {NF} {exn} (val {X}) {h} (perm_leaf k {X} decide decide decide decide))'
        return f'(@and_intro (forall (k : Access), Iff (permit k {exn}) {NF}) (Eq Nat (pfn {exn}) (add (kroot {t}) {R})) {pi} (pfn_lit {exn} {X} {h} (add (kroot {t}) {R}) decide))'
    tcase(nm, stmt, pf)
