import FormLang.Stage2.RegisterGuestEmitBuffer
import FormLang.Stage2.RegisterGuestEmitTables

/-! The actual `highest`, `decimal`, `quotient`, `write` and `separate`
paths. The power table bounds the search. Repeated subtraction, rather
than a hypothetical division instruction, computes each quotient. -/
namespace FormLang.Stage2.RegisterGuest.Emit

variable {s t u : St} {k v : Nat} {xs : List Nat} {p q : Cursor} {P Q : St → Prop}

structure Position (s t : St) : Prop where
  p : t.regs R.p = s.regs R.p
  field : t.regs R.field = s.regs R.field

theorem Position.trans (a : Position s t) (b : Position t u) : Position s u :=
  ⟨b.p.trans a.p,b.field.trans a.field⟩

private structure Saved (s t : St) : Prop extends Position s t where
  pc : t.regs R.pc = s.regs R.pc
  start : t.regs R.start = s.regs R.start
  cursor : t.regs R.cursor = s.regs R.cursor
  mem : t.mem = s.mem

private theorem Saved.wrote (h : Saved s t) : Wrote s [] t :=
  .nil h.pc h.start h.cursor h.mem

private theorem Saved.refl (s : St) : Saved s s := ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem Wrote.lower (out : Wrote s xs t) : s.regs R.cursor ≤ t.regs R.cursor := by
  rw [out.cursor]; exact Nat.le_add_right _ _

theorem Wrote.powers (out : Wrote s xs t) (low : 5120 ≤ s.regs R.cursor)
    (table : Powers s.mem) : Powers t.mem := fun i hi =>
  (out.same _ (.inl (by omega))).trans (table i hi)

theorem Print.post (run : Print p s xs q P) (f : ∀ t, P t → Q t) : Print p s xs q Q := by
  cases run with
  | done t fit path out h => exact .done t fit path out (f _ h)
  | full t over path out => exact .full t over path out

private theorem highest (fuel : Nat) (endp : k + fuel = 19) (table : Powers s.mem)
    (link : s.regs R.link = 5100+k) (val : s.regs R.val = v) (word : v < 2^64)
    (leading : k = 0 ∨ 10^k ≤ v) :
    ∃ t i, Run B.highest s B.decimal t ∧ Saved s t ∧ t.regs R.val = v ∧
      t.regs R.link = 5100+i ∧ i ≤ 19 ∧ block i v = digits v := by
  induction fuel generalizing k s with
  | zero =>
    have stop : s.regs R.link = 5119 := by omega
    refine ⟨s,k,Run.yes (l := .decimal) (decide_eq_true stop) Run.refl,.refl s,
      val,link,by omega,block_eq leading ?_⟩
    rw [show k = 19 by omega]
    exact Nat.lt_trans word (by decide)
  | succ fuel ih =>
    have go : s.regs R.link ≠ 5119 := by omega
    have next : s.mem (s.regs R.link+1) = 10^(k+1) := by
      rw [link,Nat.add_assoc]; exact table _ (by omega)
    by_cases stop : s.mem (s.regs R.link+1) > s.regs R.val
    · exact ⟨s,k,Run.no (decide_eq_false go) (Run.yes (l := .decimal)
        (decide_eq_true stop) Run.refl),.refl s,val,link,by omega,
        block_eq leading (by rwa [next,val] at stop)⟩
    · let a := setReg s R.link (s.regs R.link+1)
      have path : Run B.highest s B.highest a := Run.no (decide_eq_false go)
        (Run.no (decide_eq_false stop) (Run.assign (Run.jump (l := .highest) Run.refl)))
      obtain ⟨t,i,run,h,b,c,d,e⟩ := ih (s := a) (k := k+1) (by omega) table
        (congrArg (·+1) link) val (.inr (by rw [next,val] at stop; omega))
      exact ⟨t,i,path.trans run,⟨⟨h.p,h.field⟩,h.pc,h.start,h.cursor,h.mem⟩,b,c,d,e⟩

private theorem quotient (n : Nat) {power rem : Nat} (small : rem < power)
    (read : s.mem (s.regs R.link) = power) (value : s.regs R.val = rem + power*n) :
    ∃ t, Run B.quotient s B.write t ∧ Saved s t ∧ t.regs R.link = s.regs R.link ∧
      t.regs R.val = rem ∧ t.regs R.ch = s.regs R.ch + n := by
  induction n generalizing s with
  | zero =>
    have stop : s.regs R.val < s.mem (s.regs R.link) := by rw [read,value,Nat.mul_zero]; exact small
    exact ⟨s,Run.yes (l := .write) (decide_eq_true stop) Run.refl,.refl s,rfl,
      by rwa [Nat.mul_zero] at value,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ] at value
    have go : ¬ s.regs R.val < s.mem (s.regs R.link) := by omega
    let a := setReg (setReg s R.val (s.regs R.val - s.mem (s.regs R.link))) R.ch (s.regs R.ch+1)
    have path : Run B.quotient s B.quotient a := Run.no (decide_eq_false go)
      (Run.assign (Run.assign (Run.jump (l := .quotient) Run.refl)))
    have val : a.regs R.val = rem + power*n := by
      change s.regs R.val - s.mem (s.regs R.link) = _; omega
    obtain ⟨t,run,h,b,c,d⟩ := ih (s := a) read val
    change t.regs R.ch = s.regs R.ch+1+n at d
    exact ⟨t,path.trans run,⟨⟨h.p,h.field⟩,h.pc,h.start,h.cursor,h.mem⟩,b,c,by omega⟩

private def pushed (s : St) : St :=
  let a := store s (s.regs R.cursor) (s.regs R.ch)
  setReg (setReg a R.cursor (s.regs R.cursor + 1)) R.link (s.regs R.link - 1)

private theorem digit (table : Powers s.mem) (link : s.regs R.link = 5100+k) (hi : k ≤ 19)
    (val : s.regs R.val = v) :
    Print B.decimal s [48 + v / 10^k] (if k = 0 then B.next_field else B.decimal)
      (fun t => Position s t ∧ t.regs R.val = v % 10^k ∧ t.regs R.link = 5100+k-1) := by
  have read : s.mem (s.regs R.link) = 10^k := link ▸ table k hi
  let a := setReg s R.ch 48
  obtain ⟨u,run,h,b,c,d⟩ := quotient (s := a) (v / 10^k)
    (Nat.mod_lt _ (Nat.pow_pos (by decide))) read (val.trans (Nat.mod_add_div _ _).symm)
  have path : Run B.decimal s B.write u := Run.assign (Run.label run)
  apply Print.before path (.nil h.pc h.start h.cursor h.mem)
  by_cases room : u.regs R.cursor < u.regs R.start
  · refine .done (pushed u) (by rw [List.length_singleton,free]; omega) ?_ ?_
      ⟨⟨h.p,h.field⟩,c,congrArg (·-1) (b.trans link)⟩
    · have test : ¬ u.regs R.cursor ≥ u.regs R.start := by omega
      refine Run.no (decide_eq_false test) (Run.store (Run.assign (Run.assign ?_)))
      have pos : u.regs R.link = 5100+k := b.trans link
      split
      · rename_i eq
        exact Run.no (decide_eq_false (show ¬ u.regs R.link-1 ≥ 5100 by omega)) Run.refl
      · rename_i ne
        exact Run.yes (l := .decimal) (decide_eq_true (show u.regs R.link-1 ≥ 5100 by omega)) Run.refl
    · change u.regs R.ch = 48 + v / 10^k at d
      rw [← d]; exact .one room rfl rfl rfl rfl
  · have none : free u = 0 := by unfold free; omega
    exact .full u (by rw [none,List.length_singleton]; decide)
      (Run.yes (l := .halt) (decide_eq_true (Nat.le_of_not_gt room)) Run.refl) (.full none)

private theorem decimal (table : Powers s.mem) (low : 5120 ≤ s.regs R.cursor)
    (link : s.regs R.link = 5100+k) (hi : k ≤ 19) (val : s.regs R.val = v) :
    Print B.decimal s (block k v) B.next_field (Position s) := by
  induction k generalizing s v with
  | zero =>
    have one := digit table link hi val
    rw [Nat.pow_zero,Nat.div_one] at one
    exact one.post fun _ h => h.1
  | succ k ih =>
    have one := digit table link hi val
    rw [ite_eq_right (Nat.succ_ne_zero k)] at one
    apply one.bind (ys := block k (v % 10^(k+1)))
    intro t out h
    obtain ⟨pos,rem,prev⟩ := h
    have step := ih (out.powers low table) (Nat.le_trans low out.lower)
      (by rw [prev]; omega) (by omega) rem
    exact step.post fun _ last => pos.trans last

/-- `separate` always checks the separator itself, even for zero. `write`
then checks each digit separately. The field counter is still unchanged. -/
theorem separate (table : Powers s.mem) (low : 5120 ≤ s.regs R.cursor)
    (val : s.regs R.val = v) (word : v < 2^64) :
    Print B.separate s (s.regs R.ch :: digits v) B.next_field (Position s) := by
  by_cases room : s.regs R.cursor < s.regs R.start
  · let a := setReg (setReg (store s (s.regs R.cursor) (s.regs R.ch)) R.cursor
      (s.regs R.cursor+1)) R.link 5100
    have path : Run B.separate s B.highest a := Run.no
      (decide_eq_false (show ¬ s.regs R.cursor ≥ s.regs R.start by omega))
      (Run.store (Run.assign (Run.assign (Run.label Run.refl))))
    have one : Wrote s [s.regs R.ch] a := .one room rfl rfl rfl rfl
    have first : Print B.separate s [s.regs R.ch] B.highest (· = a) :=
      .done a (by rw [List.length_singleton,free]; omega) path one rfl
    apply first.bind (ys := digits v)
    rintro _ _ rfl
    have powers := one.powers low table
    obtain ⟨t,i,search,h,value,link,hi,eq⟩ := highest (k := 0) 19 rfl powers rfl val word (.inl rfl)
    rw [← eq]
    apply Print.before search h.wrote
    have step := decimal (h.wrote.powers (Nat.le_trans low one.lower) powers)
      (Nat.le_trans low (Nat.le_trans one.lower h.wrote.lower)) link hi value
    exact step.post fun _ endp => ⟨endp.p.trans h.p,endp.field.trans h.field⟩
  · have none : free s = 0 := by unfold free; omega
    exact .full s (by rw [none,List.length_cons]; omega)
      (Run.yes (l := .halt) (decide_eq_true (Nat.le_of_not_gt room)) Run.refl) (.full none)

end FormLang.Stage2.RegisterGuest.Emit
