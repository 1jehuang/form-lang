# view, payload_word, stack_word, read_bound, isaMem, memory
D = '(dataVA t)'
tcase('pl_c5', f'Lt (add {D} kP) (val kb204fc8)', lambda t: flt(Add(dataVA(t), KP), Lit('kb204fc8', 0x204fc8)))
C1 = lambda v: f'(leb {D} {v})'
C2 = lambda v: f'(leb (add {v} u8) (add {D} kP))'
CC = lambda v: f'(andB {C1(v)} {C2(v)})'
A = lambda v: f'(kle b (add (fileBase t) (natSub {v} {D})) eight)'
W = '(add u24 (mul u8 j))'
RHS = '(entry b (add (kroot t) four) (add three j))'
V0 = f'(natSub {G} (val KBASE))'
emit(f'''def view : KB -> Tenant -> (Nat -> Nat) -> Nat -> Nat := fun (b : KB) (t : Tenant) (rest : Nat -> Nat) (v : Nat) =>
  pick Nat {CC('v')} {A('v')} (rest v)
def isaMem : KB -> Tenant -> (Nat -> Nat) -> Nat -> Nat := fun (b : KB) (t : Tenant) (rest : Nat -> Nat) (a : Nat) =>
  view b t rest (natSub (add zero (mul u8 a)) (val KBASE))
theorem pl_andno (y : Bit) (h : Same y no) : forall (x : Bit), Same (andB x y) no :=
  bitInd (fun (x : Bit) => Same (andB x y) no) h (fun (P : Bit -> Prop) (q : P no) => q)
theorem payload_word (b : KB) (t : Tenant) (rest : Nat -> Nat) (j : Nat) (hj : Lt j (val kb256)) : Eq Nat (view b t rest {V0}) {RHS} :=
  @eq_subst Nat {Y} {V0} (fun (z : Nat) => Eq Nat (view b t rest z) {RHS}) (@eq_symm Nat {V0} {Y} (pl_shift t j))
    (@eq_trans Nat (view b t rest {Y}) {A(Y)} {RHS}
      (pick_t Nat {CC(Y)} {A(Y)} (rest {Y})
        (holds_and {C1(Y)} {C2(Y)}
          (le_trans {D} {X} {Y} (le_add_r {D} u24) (le_add_r {X} (mul u8 j)))
          (le_trans (add {Y} u8) (add {X} (val kb2048)) (add {D} kP) (pl_yb t j seven hj decide) (pl_c1 t))))
      (@eq_congr Nat Nat (natSub {Y} {D}) (mul (add three j) eight) (fun (z : Nat) => kle b (add (fileBase t) z) eight)
        (@eq_trans Nat (natSub {Y} {D}) {W} (mul (add three j) eight)
          (@eq_trans Nat (natSub {Y} {D}) (natSub (add {D} {W}) {D}) {W}
            (@eq_congr Nat Nat {Y} (add {D} {W}) (fun (z : Nat) => natSub z {D}) (add_assoc {D} u24 (mul u8 j))) (pl_cancel {D} {W}))
          (@eq_symm Nat (mul (add three j) eight) {W}
            (@eq_trans Nat (mul (add three j) eight) (add (mul three eight) (mul j eight)) {W} (add_mul_r eight j three)
              (@eq_congr Nat Nat (mul j eight) (mul eight j) (fun (z : Nat) => add (mul three eight) z) (mul_comm j eight)))))))
theorem stack_word (b : KB) (t : Tenant) (rest : Nat -> Nat) (v : Nat) (hv : wframe sp v) : Eq Nat (view b t rest v) (rest v) :=
  pick_f Nat {CC('v')} {A('v')} (rest v)
    (pl_andno {C2('v')}
      (bit_cases {C2('v')} (Same {C2('v')} no)
        (fun (s : Same {C2('v')} yes) =>
          not_lt_le (add {D} kP) (add v u8)
            (le_trans (succ (add {D} kP)) (val kb204fc8) (add v u8) (pl_c5 t)
              (le_trans (val kb204fc8) v (add v u8)
                (@and_left (Le (val kb204fc8) v) (Lt v (val kb205000))
                  (@and_left (wframe sp v -> And (Le (val kb204fc8) v) (Lt v (val kb205000))) (And (Le (val kb204fc8) v) (Lt v (val kb205000)) -> wframe sp v) (frame_bytes v) hv))
                (le_add_r v u8)))
            s (Same {C2('v')} no))
        (fun (s : Same {C2('v')} no) => s))
      {C1('v')})
theorem pl_mono_r (P a b : Nat) (h : Le a b) : Le (mul P a) (mul P b) :=
  rw_le (mul a P) (mul b P) (mul P a) (mul P b) (mul_comm a P) (mul_comm b P) (mul_le_mul_r P a b h)
theorem pl_lin (g P r Q : Nat) (hg : Lt g P) (hr : Lt r Q) : Lt (add g (mul P r)) (mul P Q) :=
  rw_le (add (succ g) (mul P r)) (mul P Q) (succ (add g (mul P r))) (mul P Q) (succ_add (mul P r) g) (eq_refl (mul P Q))
    (le_trans (add (succ g) (mul P r)) (add P (mul P r)) (mul P Q) (add_le_add_r (succ g) P hg (mul P r))
      (rw_le (add (mul P r) P) (mul P Q) (add P (mul P r)) (mul P Q) (@eq_symm Nat (add P (mul P r)) (add (mul P r) P) (add_comm P (mul P r))) (eq_refl (mul P Q))
        (pl_mono_r P (succ r) Q hr)))
theorem pl_get (b : KB) : forall (o : Nat), Lt (kbget b o) (pow2 eight) :=
  kbInd (fun (c : KB) => forall (o : Nat), Lt (kbget c o) (pow2 eight)) (fun (o : Nat) => decide)
    (fun (x : N) (c : KB) (ih : forall (o : Nat), Lt (kbget c o) (pow2 eight)) =>
      natInd (fun (o : Nat) => Lt (kbget (kbcons x c) o) (pow2 eight))
        (kb_below_lt (val (lowK eight x)) (pow2 eight) (lowK_below eight x))
        (fun (k : Nat) (u : Lt (kbget (kbcons x c) k) (pow2 eight)) => ih k)) b
theorem read_bound (b : KB) : forall (n : Nat) (o : Nat), Lt (kle b o n) (pow2 (mul eight n)) :=
  natInd (fun (n : Nat) => forall (o : Nat), Lt (kle b o n) (pow2 (mul eight n))) (fun (o : Nat) => decide)
    (fun (m : Nat) (ih : forall (o : Nat), Lt (kle b o m) (pow2 (mul eight m))) (o : Nat) =>
      rw_le (succ (kle b o (succ m))) (mul (pow2 eight) (pow2 (mul eight m))) (succ (kle b o (succ m))) (pow2 (add (mul eight m) eight)) (eq_refl (succ (kle b o (succ m))))
        (@eq_symm Nat (pow2 (add (mul eight m) eight)) (mul (pow2 eight) (pow2 (mul eight m)))
          (@eq_trans Nat (pow2 (add (mul eight m) eight)) (mul (pow2 (mul eight m)) (pow2 eight)) (mul (pow2 eight) (pow2 (mul eight m))) (pow2_add (mul eight m) eight) (mul_comm (pow2 (mul eight m)) (pow2 eight))))
        (pl_lin (kbget b o) (pow2 eight) (kle b (succ o) m) (pow2 (mul eight m)) (pl_get b o) (ih (succ o))))
theorem pl_vbound (b : KB) (t : Tenant) (rest : Nat -> Nat) (hw : forall (v : Nat), Lt (rest v) (pow2 u64)) (v : Nat) : Lt (view b t rest v) (pow2 u64) :=
  bit_cases {CC('v')} (Lt (view b t rest v) (pow2 u64))
    (fun (s : Same {CC('v')} yes) =>
      @eq_subst Nat {A('v')} (view b t rest v) (fun (z : Nat) => Lt z (pow2 u64)) (@eq_symm Nat (view b t rest v) {A('v')} (pick_t Nat {CC('v')} {A('v')} (rest v) s))
        (@eq_subst Nat (mul eight eight) u64 (fun (z : Nat) => Lt {A('v')} (pow2 z)) (eq_refl (mul eight eight)) (read_bound b eight (add (fileBase t) (natSub v {D})))))
    (fun (s : Same {CC('v')} no) =>
      @eq_subst Nat (rest v) (view b t rest v) (fun (z : Nat) => Lt z (pow2 u64)) (@eq_symm Nat (view b t rest v) (rest v) (pick_f Nat {CC('v')} {A('v')} (rest v) s)) (hw v))
''')
WI = lambda a: f'Win u64 KBASE zero (wframe (val (xr x RSP))) {a}'
M1 = f'(forall (a : Nat), {WI("a")} -> forall (p : N), Eq Nat (val p) (natSub (gaddr zero a) (val KBASE)) -> Eq Nat (val (mmem (xm x) p)) (isaMem b t rest a))'
M2 = f'(forall (a : Nat), {WI("a")} -> Lt (isaMem b t rest a) (pow2 u64))'
emit(f'''theorem memory (x : XSt) (b : KB) (t : Tenant) (rest : Nat -> Nat) (hm : forall (p : N), Eq Nat (val (mmem (xm x) p)) (view b t rest (val p)))
    (hw : forall (v : Nat), Lt (rest v) (pow2 u64)) : And {M1} {M2} :=
  @and_intro {M1} {M2}
    (fun (a : Nat) (w : {WI("a")}) (p : N) (e : Eq Nat (val p) (natSub (gaddr zero a) (val KBASE))) =>
      @eq_trans Nat (val (mmem (xm x) p)) (view b t rest (val p)) (isaMem b t rest a) (hm p)
        (@eq_congr Nat Nat (val p) (natSub (gaddr zero a) (val KBASE)) (view b t rest) e))
    (fun (a : Nat) (w : {WI("a")}) => pl_vbound b t rest hw (natSub (add zero (mul u8 a)) (val KBASE)))
''')
