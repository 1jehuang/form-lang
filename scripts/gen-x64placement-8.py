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
