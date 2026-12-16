import FormLang.Stage2.TermParserGuestReflectActions

/-!
# Output, bit scratch, and immutable input during reflection

The reference state `a` starts just after saving the selected count at
4996. No bit push may touch this count. The only other writes are to a
contiguous output interval, whose upper end is tracked in guest words.
-/
namespace FormLang.Stage2.TermParserGuest.Reflection
open SelfHost SelfHost.Stage1

private def fill : Mem → Nat → List Nat → Mem
  | m, _, [] => m
  | m, p, x :: xs => fill (Isa.upd m p x) (p+1) xs

private theorem fill_frame (m : Mem) (p : Nat) (xs : List Nat) (k : Nat)
    (outside : k < p ∨ p + xs.length ≤ k) : fill m p xs k = m k := by
  induction xs generalizing m p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at outside
    rw [fill, ih _ _ (by omega), upd_apply, ite_eq_right (by omega)]

private theorem fill_data (m : Mem) (p : Nat) (xs : List Nat) : At (fill m p xs) p xs := by
  induction xs generalizing m p with
  | nil => exact At_nil _ _
  | cons x xs ih =>
    rw [fill, At_cons, fill_frame _ _ _ p (.inl (Nat.lt_succ_self _))]
    exact ⟨by simp, ih _ _⟩

/-- The state after a sequence of stores followed by `out = out + size`. -/
def put (s : St) (xs : List Nat) : St :=
  setReg {s with mem := fill s.mem (s.regs R.out) xs} R.out (s.regs R.out + xs.length)

private def addr (d : Nat) : NamedScalar.Expr 23 true :=
  if d = 0 then .reg R.out else .bin (.reg R.out) .add (.lit (Fin.ofNat _ d))

private theorem addr_eval (s : St) {d : Nat} (small : d < 2^64) :
    (addr d).eval s = s.regs R.out + d := by
  unfold addr
  split
  · subst d; rfl
  · exact congrArg (s.regs R.out + ·) (Nat.mod_eq_of_lt small)

/-- A compact description of the long straight-line table of literals.
Offsets and word values must fit in the corresponding `Fin` operands. -/
def literals (tail : Cursor) : Nat → List Nat → Cursor
  | _, [] => tail
  | d, x :: xs => .scalar (.store (addr d) (.lit (Fin.ofNat _ x))) :: literals tail (d+1) xs

private theorem stores (tail : Cursor) (s : St) (d : Nat) (xs : List Nat)
    (fits : ∀ x ∈ xs, x < 2^64) (endpos : d + xs.length < 2^64) :
    Run (literals tail d xs) s tail {s with mem := fill s.mem (s.regs R.out+d) xs} := by
  induction xs generalizing s d with
  | nil => exact .refl
  | cons x xs ih =>
    rw [List.length_cons] at endpos
    rw [literals,fill]
    apply Run.store
    rw [addr_eval s (by omega)]
    change Run _ (store s _ (x % 2^64)) _ _
    rw [Nat.mod_eq_of_lt (fits x (.head _)), Nat.add_assoc]
    exact ih (store s (s.regs R.out+d) x) (d+1) (fun v h => fits v (.tail _ h)) (by omega)

theorem put_literals (p : Cursor) (s : St) (xs : List Nat)
    (fits : ∀ x ∈ xs, x < 2^64) (small : xs.length < 2^64) :
    Run (literals (.scalar (.assign R.out (addr xs.length)) :: p) 0 xs) s p (put s xs) := by
  apply (stores _ s 0 xs fits (by omega)).trans
  apply Run.assign
  have eq : (assigned {s with mem := fill s.mem (s.regs R.out+0) xs} R.out (addr xs.length)) =
      put s xs := by
    unfold assigned
    rw [addr_eval _ small]
    unfold addr
    split <;> rfl
  rw [eq]
  exact .refl

structure Keep (a s : St) : Prop where
  budget : s.regs R.budget = a.regs R.budget
  globals : s.regs R.globals = a.regs R.globals
  decl : s.regs R.decl = a.regs R.decl
  name : s.regs R.name = a.regs R.name
  stack : s.regs R.stack = a.regs R.stack
  scope : s.regs R.scope = a.regs R.scope
  peak : s.regs R.peak = a.regs R.peak
  app : s.regs R.app = a.regs R.app
  tok : s.regs R.tok = a.regs R.tok
  width : s.regs R.width = a.regs R.width
  base : s.regs R.base = a.regs R.base

structure Inv (a : St) (xs : List Nat) (s : St) : Prop extends Keep a s where
  low : 1048577 ≤ a.regs R.out
  cap : a.regs R.budget ≤ 524288
  status : a.mem 524286 ≠ 0
  out : s.regs R.out = a.regs R.out + xs.length
  data : At s.mem (a.regs R.out) xs
  frame : ∀ k, k < 5000 ∨ 5064 ≤ k → (k < a.regs R.out ∨ s.regs R.out ≤ k) →
    s.mem k = a.mem k

variable {a s t u : St} {xs : List Nat}

theorem Keep.trans (h : Keep a s) (k : Keep s t) : Keep a t :=
  ⟨k.budget.trans h.budget,k.globals.trans h.globals,k.decl.trans h.decl,k.name.trans h.name,
   k.stack.trans h.stack,k.scope.trans h.scope,k.peak.trans h.peak,k.app.trans h.app,
   k.tok.trans h.tok,k.width.trans h.width,k.base.trans h.base⟩

theorem Inv.start (low : 1048577 ≤ a.regs R.out) (cap : a.regs R.budget ≤ 524288)
    (status : a.mem 524286 ≠ 0) : Inv a [] a :=
  ⟨by constructor <;> rfl, low,cap,status,rfl,At_nil _ _,fun _ _ _ => rfl⟩

theorem Inv.same (h : Inv a xs s) (keep : Keep s t) (out : t.regs R.out = s.regs R.out)
    (mem : t.mem = s.mem) : Inv a xs t := by
  refine ⟨h.toKeep.trans keep,h.low,h.cap,h.status,out.trans h.out,mem.symm ▸ h.data,?_⟩
  intro k bit outside
  rw [out] at outside
  exact (congrFun mem k).trans (h.frame k bit outside)

theorem Inv.append (h : Inv a xs s) (ws : List Nat) : Inv a (xs ++ ws) (put s ws) := by
  have pos := h.out
  refine ⟨h.toKeep.trans (by constructor <;> rfl),h.low,h.cap,h.status,?_,?_,?_⟩
  · change s.regs R.out + ws.length = _
    rw [List.length_append,pos,Nat.add_assoc]
  · rw [At_append, ← pos]
    exact ⟨At_frame h.data (fun k _ hi => fill_frame _ _ _ k (.inl (by omega))), fill_data _ _ _⟩
  · intro k bit outside
    change k < _ ∨ s.regs R.out + ws.length ≤ k at outside
    exact (fill_frame _ _ _ k (by omega)).trans (h.frame k bit (by omega))

theorem Inv.scratch (h : Inv a xs s) {p : Nat} (v : Nat) (lo : 5000 ≤ p) (hi : p < 5064) :
    Inv a xs (store s p v) := by
  have := h.low
  refine ⟨h.toKeep.trans (by constructor <;> rfl),h.low,h.cap,h.status,h.out,
    At_upd_out h.data (by omega),?_⟩
  intro k bit outside
  exact (ite_eq_right (by omega : k ≠ p)).trans (h.frame k bit outside)

theorem Inv.below (h : Inv a xs s) (ws : List Nat) (k : Nat) (small : k < 1048577) :
    (put s ws).mem k = s.mem k := by
  have := h.low
  have := h.out
  exact fill_frame _ _ _ k (.inl (by omega))

theorem Inv.count (h : Inv a xs s) : s.mem 4996 = a.mem 4996 :=
  h.frame _ (.inl (by decide)) (.inl (Nat.lt_of_lt_of_le (by decide) h.low))

/-- Reaching any of the three successful budget tests rules out its
`invalid` edge, since neither the output nor bit scratch can clear status. -/
theorem Inv.check (h : Inv a xs s) {p : Cursor}
    (ok : Success (.branch ⟨.reg R.n,.gt,.reg R.budget⟩ Label.invalid.bytes :: p) s u) :
    s.regs R.n ≤ a.regs R.budget ∧ Success p s u := by
  by_cases full : s.regs R.n > s.regs R.budget
  · have bad : Success B.invalid s u := ok.after (.yes (decide_eq_true full) .refl)
    have eq := h.frame 524286 (.inr (by decide)) (.inl (Nat.lt_of_lt_of_le (by decide) h.low))
    exact False.elim (bad.invalid (eq ▸ h.status))
  exact ⟨h.budget ▸ Nat.le_of_not_gt full,ok.after (.no (decide_eq_false full) .refl)⟩

/-- The row reservation still contains two actions per unread field. -/
def Credit (s : St) (fields : Nat) : Prop :=
  s.regs R.out + 4*fields ≤ 1048577 + 2*s.regs R.n

theorem Inv.read (h : Inv a xs s) {n : Nat} (credit : Credit s n)
    (bound : s.regs R.n ≤ a.regs R.budget) (base : 8000000 ≤ a.regs R.base) :
    s.mem (s.regs R.base + s.regs R.pc) = a.mem (a.regs R.base + s.regs R.pc) := by
  have := h.cap
  unfold Credit at credit
  rw [h.base]
  exact h.frame _ (.inr (by omega)) (.inr (by omega))

end FormLang.Stage2.TermParserGuest.Reflection
