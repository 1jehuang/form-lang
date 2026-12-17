import FormLang.Stage2.RegisterGuestWire

/-! The `index` and `power` loops overwrite their own entries, regardless
of incoming RAM. Both loops include the last entry: the target of a final
label and the power needed by a 20-digit word, respectively. -/
namespace FormLang.Stage2.RegisterGuest.Emit
open NamedControl (ptr)

variable {s t : St} {k last : Nat}

def Indexed (m : Nat → Nat) (last : Nat) := ∀ i, i ≤ last → m (ptr i + 100000) = i

def Powers (m : Nat → Nat) := ∀ i, i ≤ 19 → m (5100+i) = 10^i

theorem store_mem (s : St) (p v i : Nat) :
    (store s p v).mem i = if i = p then v else s.mem i := rfl

private structure IndexPost (s t : St) (k last : Nat) : Prop where
  pc : t.regs R.pc = s.regs R.pc
  cursor : t.regs R.cursor = s.regs R.cursor
  count : t.regs R.count = last
  table : ∀ i, k ≤ i → i ≤ last → t.mem (ptr i + 100000) = i
  same : ∀ i, i < ptr k + 100000 ∨ ptr last + 100000 < i → t.mem i = s.mem i

private theorem index (fuel : Nat) (endp : k + fuel = last)
    (pc : s.regs R.pc = ptr last) (p : s.regs R.p = ptr k) (count : s.regs R.count = k) :
    ∃ t, Run B.index s B.powers t ∧ IndexPost s t k last := by
  induction fuel generalizing s k with
  | zero =>
    have stop : s.regs R.p = s.regs R.pc := by rw [pc,p,← endp,Nat.add_zero]
    refine ⟨store s (s.regs R.p + 100000) (s.regs R.count),
      Run.store (Run.yes (l := .powers) (decide_eq_true stop) Run.refl),
      rfl,rfl,show s.regs R.count = last by omega,?_,?_⟩
    · intro i lo hi
      rw [store_mem,p,count,show i = k by omega,ite_eq_left rfl]
    · intro i away
      rw [store_mem,ite_eq_right (show i ≠ s.regs R.p + 100000 by unfold ptr at p away; omega)]
  | succ fuel ih =>
    have go : s.regs R.p ≠ s.regs R.pc := by rw [pc,p]; unfold ptr; omega
    let u := setReg (setReg (store s (s.regs R.p + 100000) (s.regs R.count))
      R.p (s.regs R.p+4)) R.count (s.regs R.count+1)
    have path : Run B.index s B.index u := Run.store (Run.no (decide_eq_false go)
      (Run.assign (Run.assign (Run.jump (l := .index) Run.refl))))
    have next : u.regs R.p = ptr (k+1) := by
      change s.regs R.p + 4 = _; rw [p]; unfold ptr; omega
    obtain ⟨t,run,h⟩ := ih (s := u) (k := k+1) (by omega) pc next (congrArg (·+1) count)
    have mem (i : Nat) : u.mem i = if i = ptr k + 100000 then k else s.mem i := by
      change Isa.upd s.mem (s.regs R.p + 100000) (s.regs R.count) i = _
      rw [Isa.upd,p,count]
    refine ⟨t,path.trans run,h.pc,h.cursor,h.count,?_,?_⟩
    · intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · rw [h.same _ (.inl (by unfold ptr; omega)),mem,ite_eq_left rfl]
      · exact h.table _ lt hi
    · intro i away
      rw [h.same _ (by unfold ptr at *; omega),mem,ite_eq_right (by unfold ptr at *; omega)]

private structure PowerPost (s t : St) (k : Nat) : Prop where
  pc : t.regs R.pc = s.regs R.pc
  cursor : t.regs R.cursor = s.regs R.cursor
  count : t.regs R.count = s.regs R.count
  table : ∀ i, k ≤ i → i ≤ 19 → t.mem (5100+i) = 10^i
  same : ∀ i, i < 5100+k ∨ 5119 < i → t.mem i = s.mem i

private def powerStep (s : St) : St :=
  let x := s.regs R.val
  let y := x+x
  let z := y+y
  let u := setReg (setReg (store s (s.regs R.link) x) R.twice y) R.quad z
  setReg (setReg u R.val (z+z+y)) R.link (s.regs R.link+1)

private theorem power (fuel : Nat) (endp : k + fuel = 19)
    (link : s.regs R.link = 5100+k) (val : s.regs R.val = 10^k) :
    ∃ t, Run B.power s B.header t ∧ PowerPost s t k := by
  induction fuel generalizing s k with
  | zero =>
    have stop : s.regs R.link = 5119 := by omega
    refine ⟨store s (s.regs R.link) (s.regs R.val),
      Run.store (Run.yes (l := .header) (decide_eq_true stop) Run.refl),rfl,rfl,rfl,?_,?_⟩
    · intro i lo hi
      change Isa.upd s.mem (s.regs R.link) (s.regs R.val) _ = _
      rw [Isa.upd,link,val,show i = k by omega,ite_eq_left rfl]
    · intro i away
      exact ite_eq_right (show i ≠ s.regs R.link by omega)
  | succ fuel ih =>
    have go : s.regs R.link ≠ 5119 := by omega
    have path : Run B.power s B.power (powerStep s) := Run.store (Run.no (decide_eq_false go)
      (Run.assign (Run.assign (Run.assign (Run.assign (Run.jump (l := .power) Run.refl))))))
    have next : (powerStep s).regs R.val = 10^(k+1) := by
      let x := s.regs R.val
      let y := x+x
      let z := y+y
      change z+z+y = _
      rw [Nat.pow_succ,← val]; unfold z y x; omega
    obtain ⟨t,run,h⟩ := ih (s := powerStep s) (k := k+1) (by omega) (congrArg (·+1) link) next
    have mem (i : Nat) : (powerStep s).mem i = if i = 5100+k then 10^k else s.mem i := by
      change Isa.upd s.mem (s.regs R.link) (s.regs R.val) i = _
      rw [Isa.upd,link,val]
    refine ⟨t,path.trans run,h.pc,h.cursor,h.count,?_,?_⟩
    · intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · rw [h.same _ (.inl (by omega)),mem,ite_eq_left rfl]
      · exact h.table _ lt hi
    · intro i away
      rw [h.same _ (by omega),mem,ite_eq_right (by omega)]

structure Tables (s t : St) (last : Nat) : Prop where
  pc : t.regs R.pc = ptr last
  cursor : t.regs R.cursor = s.regs R.cursor
  count : t.regs R.count = last
  index : Indexed t.mem last
  powers : Powers t.mem
  same : ∀ i, (i < 5100 ∨ 5119 < i) → (i < 110000 ∨ ptr last + 100000 < i) → t.mem i = s.mem i

theorem tables (pc : s.regs R.pc = ptr last) (body : s.regs R.pc ≠ s.regs R.gap) :
    ∃ t, Run B.finish s B.header t ∧ Tables s t last := by
  let a := setReg (setReg s R.p 10000) R.count 0
  have start : Run B.finish s B.index a := Run.no (decide_eq_false body)
    (Run.assign (Run.assign (Run.label Run.refl)))
  obtain ⟨u,path,h⟩ := index (s := a) (k := 0) last (Nat.zero_add _) pc rfl rfl
  let b := setReg (setReg u R.link 5100) R.val 1
  have begin : Run B.powers u B.power b := Run.assign (Run.assign (Run.label Run.refl))
  obtain ⟨t,run,j⟩ := power (s := b) (k := 0) 19 rfl rfl rfl
  refine ⟨t,start.trans (path.trans (begin.trans run)),j.pc.trans (h.pc.trans pc),
    j.cursor.trans h.cursor,j.count.trans h.count,?_,fun i hi => j.table _ (Nat.zero_le _) hi,?_⟩
  · intro i hi
    rw [j.same _ (.inr (by unfold ptr; omega))]
    exact h.table _ (Nat.zero_le _) hi
  · intro i low high
    exact (j.same i low).trans (h.same i high)

/-- The rejected empty body includes a setup-only vector program. -/
theorem empty (stop : s.regs R.pc = s.regs R.gap) : Run B.finish s B.halt s :=
  Run.yes (l := .halt) (decide_eq_true stop) Run.refl

end FormLang.Stage2.RegisterGuest.Emit
