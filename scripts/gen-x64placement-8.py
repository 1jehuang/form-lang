AT = '(allT (fun (t : Tenant) => beq (jobCR3 b t) (mul (kroot t) kP)))'
CR = '(natDiv (jobCR3 b t) kP)'
emit(f'''theorem pl_hc (b : KB) (h : Holds (accept b)) : Holds (check b) := kand_l {AT} (check b) h
theorem pl_cr3 (b : KB) (h : Holds (accept b)) (t : Tenant) : Eq Nat {CR} (kroot t) :=
  @eq_trans Nat {CR} (natDiv (mul (kroot t) kP) kP) (kroot t)
    (@eq_congr Nat Nat (jobCR3 b t) (mul (kroot t) kP) (fun (z : Nat) => natDiv z kP)
      (beq_sound (jobCR3 b t) (mul (kroot t) kP) (allT_sound (fun (t : Tenant) => beq (jobCR3 b t) (mul (kroot t) kP)) (kand_r {AT} (check b) h) t)))
    (kd_mul_div_self kP (kroot t) (kd_pow2_pos kn12))
''')
tcase('pl_s512', 'Lt (slot t) kn512', lambda t: 'decide')
NF = '(Not (Eq Access k afetch))'

VIs = 'And (Eq Nat (index v kn39) zero) (And (Eq Nat (index v kn30) zero) (And (Eq Nat (index v kn21) one) (And (Eq Nat (index v kn12) s) (Eq Nat (natMod v kP) off))))'
parts = ['(Eq Nat (index v kn39) zero)', '(Eq Nat (index v kn30) zero)', '(Eq Nat (index v kn21) one)', '(Eq Nat (index v kn12) s)', '(Eq Nat (natMod v kP) off)']
def proj(n):
    # n-th component of right-nested And over parts
    t = 'vi'
    for i in range(n):
        rest = 'And ' + ' '.join(parts[i+1:]) if len(parts[i+1:]) > 1 else parts[i+1]
        rest = nest(parts[i+1:])
        t = f'(@and_right {parts[i]} {rest} {t})'
    if n < 4:
        t = f'(@and_left {parts[n]} {nest(parts[n+1:])} {t})'
    return t
def nest(ps):
    if len(ps) == 1: return ps[0]
    return f'(And {ps[0]} {nest(ps[1:])})'
E = ['(expected t zero zero)', '(expected t one zero)', '(expected t two one)', '(expected t three s)']
Rn = ['(add (kroot t) one)', '(add (kroot t) two)', '(add (kroot t) three)']
def efacts(L):
    e = E[L]; PA = f'(forall (k : Access), permit k {e})'; PF = f'(Eq Nat (pfn {e}) {Rn[L]})'; NB = f'(Not (big {e}))'
    q = f'(@and_left {PA} (And {PF} {NB}) (pl_e{L} t) k)'
    f = f'(@and_left {PF} {NB} (@and_right {PA} (And {PF} {NB}) (pl_e{L} t)))'
    n = f'(@and_right {PF} {NB} (@and_right {PA} (And {PF} {NB}) (pl_e{L} t)))'
    return q, f, n
def hent(R, K, idx, l, iproof, hi):
    return f'(@eq_trans Nat (entry b {R} (index v {K})) (entry b {R} {idx}) (expected t {l} {idx}) (@eq_congr Nat Nat (index v {K}) {idx} (fun (z : Nat) => entry b {R} z) {iproof}) (checked b (pl_hc b h) t {l} decide {idx} {hi}))'
h0 = hent('(kroot t)', 'kn39', 'zero', 'zero', proj(0), 'decide')
h1 = hent(Rn[0], 'kn30', 'zero', 'one', proj(1), 'decide')
h2 = hent(Rn[1], 'kn21', 'one', 'two', proj(2), 'decide')
h3 = hent(Rn[2], 'kn12', 's', 'three', proj(3), 'hs')
q0, f0, _ = efacts(0); q1, f1, n1 = efacts(1); q2, f2, n2 = efacts(2)
Z = f'(And {NF} (Eq Nat p (add (mul Rf kP) off)))'
X3 = '(add (mul (pfn (expected t three s)) kP) (natMod v kP))'; Y3 = '(add (mul Rf kP) off)'
T3 = f'(And (permit k (expected t three s)) (Eq Nat p {X3}))'
emit(f"""theorem walk_t (b : KB) (h : Holds (accept b)) (t : Tenant) (k : Access) (v p s off Rf : Nat) (hs : Lt s kn512) (vi : {VIs})
    (lp : Iff (permit k (expected t three s)) {NF}) (lf : Eq Nat (pfn (expected t three s)) Rf) :
    Iff (Walk b {CR} k v p) {Z} :=
  pl_iff_ent (fun (z : Nat) => Walk b z k v p) {Z} {CR} (kroot t) (pl_cr3 b h t)
    (pl_iff_trans (Walk b (kroot t) k v p) {T3} {Z}
      (walk_iff b (kroot t) {Rn[0]} {Rn[1]} {Rn[2]} k v p {E[0]} {E[1]} {E[2]} {E[3]} {h0} {f0} {q0} {h1} {f1} {q1} {n1} {h2} {f2} {q2} {n2} {h3})
      (pl_iff_and (permit k (expected t three s)) {NF} (Eq Nat p {X3}) (Eq Nat p {Y3}) lp
        (pl_iff_eq p {X3} {Y3}
          (@eq_trans Nat {X3} (add (mul Rf kP) (natMod v kP)) {Y3}
            (@eq_congr Nat Nat (pfn (expected t three s)) Rf (fun (z : Nat) => add (mul z kP) (natMod v kP)) lf)
            (@eq_congr Nat Nat (natMod v kP) off (fun (z : Nat) => add (mul Rf kP) z) {proj(4)})))))
""")

n4 = '(n0 (n0 (n1 nz)))'
K12 = '(kp2 kn12)'
A = '(val kb200000)'; M = '(val kb204000)'
F4 = '(mul four kP)'
NM = f'(nmul {n4} {K12})'
def LP(L, k='k'):
    e = '(expected t three (slot t))' if L == 'd' else '(expected t three four)'
    R = '(add (kroot t) four)' if L == 'd' else '(add (kroot t) five)'
    PA = f'(forall (k : Access), Iff (permit k {e}) {NF})'
    PF = f'(Eq Nat (pfn {e}) {R})'
    nm = 'pl_ld' if L == 'd' else 'pl_ls'
    return f'(@and_left {PA} {PF} ({nm} t) {k})', f'(@and_right {PA} {PF} ({nm} t))'
WD = lambda k, v: f'(Walk b {CR} {k} {v} p)'
X = f'(natSub v {M})'
SX = f'(And (Lt {X} kP) (Eq Nat v (add {A} (add {F4} {X}))))'
FR = f'(And (Le (val kb204fc8) v) (Lt v (val kb205000)))'
ld, lf_d = LP('d'); ls, lf_s = LP('s')
OFF = '(add u24 (add (mul u8 j) i))'
A0 = '(add (natSub (add zero (mul u8 (add (base t) j))) (val KBASE)) i)'
A1 = '(add (add (add (dataVA t) u24) (mul u8 j)) i)'
DV = f'(add (dataVA t) {OFF})'
W3 = f'(Lt {A0} (natSub (natSub sp n48) (val KBASE)))'
WB = f'(And (Eq Nat {A0} {A1}) (And (Lt {A0} (add (dataVA t) kP)) {W3}))'
eAD = f'''(@eq_trans Nat {A0} {A1} {DV} (@and_left (Eq Nat {A0} {A1}) (And (Lt {A0} (add (dataVA t) kP)) {W3}) (word_bytes t j i hj hi))
      (@eq_trans Nat {A1} (add (add (dataVA t) u24) (add (mul u8 j) i)) {DV} (add_assoc (add (dataVA t) u24) (mul u8 j) i) (add_assoc (dataVA t) u24 (add (mul u8 j) i))))'''
PS = '(add (mul (add (kroot t) five) kP) (natSub v (val kb204000)))'
PD = f'(add (dataPA t) {OFF})'
emit(f"""theorem pl_mp (P Q : Prop) (h : Iff P Q) : P -> Q := @and_left (P -> Q) (Q -> P) h
theorem pl_e4k : Eq Nat {F4} (val {NM}) :=
  @eq_trans Nat {F4} (mul (val {n4}) (val {K12})) (val {NM})
    (@eq_congr Nat Nat kP (val {K12}) (fun (z : Nat) => mul four z) (@eq_symm Nat (val {K12}) kP (kp2_val kn12)))
    (@eq_symm Nat (val {NM}) (mul (val {n4}) (val {K12})) (nmul_sound {n4} {K12}))
theorem pl_v4 : Eq Nat {M} (add {A} {F4}) :=
  @eq_trans Nat {M} (val (nadd kb200000 {NM})) (add {A} {F4}) (neq_sound kb204000 (nadd kb200000 {NM}) decide)
    (@eq_trans Nat (val (nadd kb200000 {NM})) (add {A} (val {NM})) (add {A} {F4}) (nadd_sound kb200000 {NM})
      (@eq_congr Nat Nat (val {NM}) {F4} (fun (z : Nat) => add {A} z) (@eq_symm Nat {F4} (val {NM}) pl_e4k)))
theorem pl_k54 : Eq Nat (natSub (val kb205000) {M}) kP :=
  @eq_trans Nat (natSub (val kb205000) {M}) (val (nsub kb205000 kb204000)) kP (@eq_symm Nat (val (nsub kb205000 kb204000)) (natSub (val kb205000) {M}) (nsub_sound kb205000 kb204000))
    (@eq_trans Nat (val (nsub kb205000 kb204000)) (val {K12}) kP (neq_sound (nsub kb205000 kb204000) {K12} decide) (kp2_val kn12))
theorem pl_sx (v : Nat) (hv : wframe sp v) : {SX} :=
  @and_intro (Lt {X} kP) (Eq Nat v (add {A} (add {F4} {X})))
    (@eq_subst Nat (natSub (val kb205000) {M}) kP (fun (z : Nat) => Lt {X} z) pl_k54
      (lt_sub_mono v (val kb205000) {M} (le_trans {M} (val kb204fc8) v (pl_le kb204000 kb204fc8 decide) (@and_left (Le (val kb204fc8) v) (Lt v (val kb205000)) (pl_mp (wframe sp v) {FR} (frame_bytes v) hv)))
        (@and_right (Le (val kb204fc8) v) (Lt v (val kb205000)) (pl_mp (wframe sp v) {FR} (frame_bytes v) hv))))
    (@eq_trans Nat v (add {X} {M}) (add {A} (add {F4} {X}))
      (@eq_symm Nat (add {X} {M}) v (sub_add_le {M} v (le_trans {M} (val kb204fc8) v (pl_le kb204000 kb204fc8 decide) (@and_left (Le (val kb204fc8) v) (Lt v (val kb205000)) (pl_mp (wframe sp v) {FR} (frame_bytes v) hv)))))
      (@eq_trans Nat (add {X} {M}) (add {M} {X}) (add {A} (add {F4} {X})) (add_comm {X} {M})
        (@eq_trans Nat (add {M} {X}) (add (add {A} {F4}) {X}) (add {A} (add {F4} {X}))
          (@eq_congr Nat Nat {M} (add {A} {F4}) (fun (z : Nat) => add z {X}) pl_v4) (add_assoc {A} {F4} {X}))))
theorem data_walk (b : KB) (h : Holds (accept b)) (t : Tenant) (k : Access) (off : Nat) (ho : Lt off kP) (p : Nat) :
    Iff {WD('k', '(add (dataVA t) off)')} (And {NF} (Eq Nat p (add (dataPA t) off))) :=
  walk_t b h t k (add (dataVA t) off) p (slot t) off (add (kroot t) four) (pl_s512 t)
    (vidx (slot t) off (add (dataVA t) off) (pl_s512 t) ho (add_assoc {A} (mul (slot t) kP) off)) {ld} {lf_d}
theorem stack_walk (b : KB) (h : Holds (accept b)) (t : Tenant) (k : Access) (v : Nat) (hv : wframe sp v) (p : Nat) :
    Iff {WD('k', 'v')} (And {NF} (Eq Nat p {PS})) :=
  walk_t b h t k v p four {X} (add (kroot t) five) decide
    (vidx four {X} v decide (@and_left (Lt {X} kP) (Eq Nat v (add {A} (add {F4} {X}))) (pl_sx v hv)) (@and_right (Lt {X} kP) (Eq Nat v (add {A} (add {F4} {X}))) (pl_sx v hv))) {ls} {lf_s}
theorem separated (b : KB) (h : Holds (accept b)) (t : Tenant) (j i v p : Nat) (hj : Lt j (val kb256)) (hi : Lt i u8) (hv : wframe sp v)
    (rd : {WD('aread', A0)}) (k : Access) : Not {WD('k', 'v')} :=
  fun (w : {WD('k', 'v')}) =>
    kd_dm_nolt kP (add (kroot t) four) (add (kroot t) five) {OFF} {X}
      (add_le_cancel_l (succ {OFF}) kP (dataVA t) (@eq_subst Nat {A0} {DV} (fun (z : Nat) => Lt z (add (dataVA t) kP)) {eAD}
        (@and_left (Lt {A0} (add (dataVA t) kP)) {W3} (@and_right (Eq Nat {A0} {A1}) (And (Lt {A0} (add (dataVA t) kP)) {W3}) (word_bytes t j i hj hi)))))
      (@eq_trans Nat {PD} p {PS}
        (@eq_symm Nat p {PD} (@and_right (Not (Eq Access aread afetch)) (Eq Nat p {PD}) (pl_mp {WD('aread', DV)} (And (Not (Eq Access aread afetch)) (Eq Nat p {PD})) (data_walk b h t aread {OFF}
          (add_le_cancel_l (succ {OFF}) kP (dataVA t) (@eq_subst Nat {A0} {DV} (fun (z : Nat) => Lt z (add (dataVA t) kP)) {eAD}
            (@and_left (Lt {A0} (add (dataVA t) kP)) {W3} (@and_right (Eq Nat {A0} {A1}) (And (Lt {A0} (add (dataVA t) kP)) {W3}) (word_bytes t j i hj hi))))) p)
          (@eq_subst Nat {A0} {DV} (fun (z : Nat) => {WD('aread', 'z')}) {eAD} rd))))
        (@and_right {NF} (Eq Nat p {PS}) (pl_mp {WD('k', 'v')} (And {NF} (Eq Nat p {PS})) (stack_walk b h t k v hv p) w)))
      (le_refl (add (kroot t) five)) Falsity
""")
