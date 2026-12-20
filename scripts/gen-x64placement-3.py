# word_bytes, raw_fails, span
GA = lambda a: f'(add zero (mul u8 {a}))'
X = '(add (dataVA t) u24)'
Y = f'(add {X} (mul u8 j))'
emit(f'''def kb2048 : N := {lit(2048)}
theorem pl_cancel (k y : Nat) : Eq Nat (natSub (add k y) k) y :=
  @eq_subst Nat (add y k) (add k y) (fun (z : Nat) => Eq Nat (natSub z k) y) (add_comm y k) (add_sub_cancel y k)
theorem pl_shift (t : Tenant) (j : Nat) : Eq Nat (natSub {GA('(add (base t) j)')} (val KBASE)) {Y} :=
  @eq_subst Nat (add (val KBASE) {Y}) {GA('(add (base t) j)')} (fun (z : Nat) => Eq Nat (natSub z (val KBASE)) {Y})
    (@eq_symm Nat {GA('(add (base t) j)')} (add (val KBASE) {Y}) (scaled t j)) (pl_cancel (val KBASE) {Y})
theorem pl_j8 (j : Nat) (hj : Lt j (val kb256)) : Le (mul u8 (succ j)) (val kb2048) :=
  rw_le (mul (succ j) u8) (mul (val kb256) u8) (mul u8 (succ j)) (val kb2048) (kd_mul_comm u8 (succ j)) {feq(Mul(Lit('kb256',256),U8),2048)}
    (mul_le_mul_r u8 (succ j) (val kb256) hj)
theorem pl_yb (t : Tenant) (j i : Nat) (hj : Lt j (val kb256)) (hi : Lt i u8) : Le (succ (add {Y} i)) (add {X} (val kb2048)) :=
  le_trans (add {Y} (succ i)) (add {Y} u8) (add {X} (val kb2048)) (add_le_add_l (succ i) u8 {Y} hi)
    (rw_le (add {X} (mul u8 (succ j))) (add {X} (val kb2048)) (add {Y} u8) (add {X} (val kb2048))
      (@eq_symm Nat (add {Y} u8) (add {X} (mul u8 (succ j))) (add_assoc {X} (mul u8 j) u8)) (eq_refl (add {X} (val kb2048)))
      (add_le_add_l (mul u8 (succ j)) (val kb2048) {X} (pl_j8 j hj)))
''')
def tcase(name, stmt, f):
    emit(f'theorem {name} : forall (t : Tenant), {stmt} :=\n  tenantInd (fun (t : Tenant) => {stmt}) {f("ta")} {f("tb")}')
XE = lambda t: Add(dataVA(t), U24)
B2048 = Lit('kb2048', 2048)
tcase('pl_c1', f'Le (add {X} (val kb2048)) (add (dataVA t) kP)', lambda t: fle(Add(XE(t), B2048), Add(dataVA(t), KP)))
tcase('pl_c2', f'Le (add {X} (val kb2048)) (val kb204fc8)', lambda t: fle(Add(XE(t), B2048), Lit('kb204fc8', 0x204fc8)))
tcase('pl_c3', f'Lt (add (val KBASE) (add {X} (val kb2048))) (pow2 u64)', lambda t: flt(Add(KB, Add(XE(t), B2048)), P2('u64', 64)))
tcase('pl_c4', f'Lt {GA("(cursor t)")} (val KBASE)', lambda t: flt(Add(Sm('zero', 0), Mul(U8, cursor(t))), KB))

G = GA('(add (base t) j)')
V = f'(add (natSub {G} (val KBASE)) i)'
SPL = '(natSub (natSub sp n48) (val KBASE))'
WB = f'And (Eq Nat {V} (add {Y} i)) (And (Lt {V} (add (dataVA t) kP)) (Lt {V} {SPL}))'
emit(f"""theorem pl_sa (a b : Nat) : Eq Nat (add a (succ b)) (succ (add a b)) := eq_refl (add a (succ b))
theorem pl_ltrw (a b c : Nat) (e : Eq Nat a b) (h : Lt b c) : Lt a c :=
  rw_le (succ b) c (succ a) c (@eq_congr Nat Nat b a succ (@eq_symm Nat a b e)) (eq_refl c) h
theorem raw_fails (x : XSt) (t : Tenant) : Not (Win u64 KBASE zero (wframe (val (xr x RSP))) (cursor t)) :=
  fun (h : Win u64 KBASE zero (wframe (val (xr x RSP))) (cursor t)) =>
    not_lt_le {GA('(cursor t)')} (val KBASE) (pl_c4 t) (@and_left (Le (val KBASE) {GA('(cursor t)')}) (And (Lt {GA('(cursor t)')} (pow2 u64)) (Not (wframe (val (xr x RSP)) (natSub {GA('(cursor t)')} (val KBASE))))) h) Falsity
theorem word_bytes (t : Tenant) (j i : Nat) (hj : Lt j (val kb256)) (hi : Lt i u8) : {WB} :=
  @and_intro (Eq Nat {V} (add {Y} i)) (And (Lt {V} (add (dataVA t) kP)) (Lt {V} {SPL}))
    (@eq_congr Nat Nat (natSub {G} (val KBASE)) {Y} (fun (z : Nat) => add z i) (pl_shift t j))
    (@and_intro (Lt {V} (add (dataVA t) kP)) (Lt {V} {SPL})
      (pl_ltrw {V} (add {Y} i) (add (dataVA t) kP) (@eq_congr Nat Nat (natSub {G} (val KBASE)) {Y} (fun (z : Nat) => add z i) (pl_shift t j))
        (le_trans (succ (add {Y} i)) (add {X} (val kb2048)) (add (dataVA t) kP) (pl_yb t j i hj hi) (pl_c1 t)))
      (pl_ltrw {V} (add {Y} i) {SPL} (@eq_congr Nat Nat (natSub {G} (val KBASE)) {Y} (fun (z : Nat) => add z i) (pl_shift t j))
        (rw_le (succ (add {Y} i)) (val kb204fc8) (succ (add {Y} i)) {SPL} (eq_refl (succ (add {Y} i))) (@eq_symm Nat {SPL} (val kb204fc8) pl_flo)
          (le_trans (succ (add {Y} i)) (add {X} (val kb2048)) (val kb204fc8) (pl_yb t j i hj hi) (pl_c2 t)))))
""")
R = '(val (xr x RSP))'
KY = f'(add (val KBASE) {Y})'
FR = f'(natSub {G} (val KBASE))'
HJ = '(le_trans (succ j) n (val kb256) hj0 hn)'
PRE = f'(x : XSt) (hx : Eq Nat {R} sp) (t : Tenant) (n : Nat) (hn : Le n (val kb256)) (j : Nat) (hj0 : Lt j n)'
emit(f"""theorem span_a {PRE} : Le (val KBASE) {G} :=
    rw_le (val KBASE) {KY} (val KBASE) {G} (eq_refl (val KBASE)) (@eq_symm Nat {G} {KY} (scaled t j)) (le_add_r (val KBASE) {Y})
theorem span_b0 {PRE} : Le (succ {KY}) (add (val KBASE) (add {X} (val kb2048))) :=
    (rw_le (add (val KBASE) (succ {Y})) (add (val KBASE) (add {X} (val kb2048))) (succ {KY}) (add (val KBASE) (add {X} (val kb2048))) (pl_sa (val KBASE) {Y}) (eq_refl (add (val KBASE) (add {X} (val kb2048)))) (add_le_add_l (succ {Y}) (add {X} (val kb2048)) (val KBASE) (pl_yb t j zero {HJ} decide)))
theorem span_b {PRE} : Lt {G} (pow2 u64) :=
      (pl_ltrw {G} {KY} (pow2 u64) (scaled t j)
        (le_trans (succ {KY}) (add (val KBASE) (add {X} (val kb2048))) (pow2 u64)
          (span_b0 x hx t n hn j hj0)
          (lt_le (add (val KBASE) (add {X} (val kb2048))) (pow2 u64) (pl_c3 t))))
theorem span_c {PRE} : Not (wframe {R} {FR}) :=
      (fun (fr : wframe {R} {FR}) =>
        not_lt_le {Y} (val kb204fc8)
          (le_trans (succ {Y}) (add {X} (val kb2048)) (val kb204fc8) (pl_yb t j zero {HJ} decide) (pl_c2 t))
          (rw_le (val kb204fc8) {FR} (val kb204fc8) {Y} (eq_refl (val kb204fc8)) (pl_shift t j)
            (@and_left (Le (val kb204fc8) {FR}) (Lt {FR} (val kb205000))
              (@and_left (wframe sp {FR} -> And (Le (val kb204fc8) {FR}) (Lt {FR} (val kb205000))) (And (Le (val kb204fc8) {FR}) (Lt {FR} (val kb205000)) -> wframe sp {FR}) (frame_bytes {FR})
                (@eq_subst Nat {R} sp (fun (z : Nat) => wframe z {FR}) hx fr))))
          Falsity)
theorem span (x : XSt) (hx : Eq Nat {R} sp) (t : Tenant) (n : Nat) (hn : Le n (val kb256)) : forall (j : Nat), Lt j n -> Win u64 KBASE zero (wframe {R}) (add (base t) j) :=
  fun (j : Nat) (hj0 : Lt j n) =>
  @and_intro (Le (val KBASE) {G}) (And (Lt {G} (pow2 u64)) (Not (wframe {R} {FR})))
    (span_a x hx t n hn j hj0)
    (@and_intro (Lt {G} (pow2 u64)) (Not (wframe {R} {FR})) (span_b x hx t n hn j hj0) (span_c x hx t n hn j hj0))
""")
