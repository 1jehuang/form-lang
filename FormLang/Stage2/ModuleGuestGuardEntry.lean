import FormLang.Stage2.ModuleGuestSafeInput

/-! Safety from arbitrary scratch and either input placement. Each step to
`advance` extends a checked ASCII prefix. The first NUL saves the local
cursor, and only the second NUL can transfer control to the row scanner. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {s : St} {m : Nat → Nat} {p r : Nat} {d : Region}

private def Placement (m : Nat → Nat) :=
  (m 5006 = 524288 ∧ m 5007 = 655362) ∨ (m 5006 = 8500000 ∧ m 5007 = 9286434)

private def Seen (m : Nat → Nat) (p r : Nat) :=
  r = 0 ∨ (m 5006 < r ∧ r ≤ p ∧ m (r-1) = 0)

private structure Scan (m : Nat → Nat) (p r : Nat) : Prop where
  count : m 524285 = 0
  placed : Placement m
  lo : m 5006 ≤ p
  ascii : ∀ i, m 5006 ≤ i → i < p → m i ≤ 127
  seen : Seen m p r

private theorem Scan.step {r' : Nat} (a : Scan m p r) (small : m p ≤ 127)
    (seen : Seen m (p+1) r') : Scan m (p+1) r' := by
  refine ⟨a.count,a.placed,Nat.le_succ_of_le a.lo,?_,seen⟩
  intro i lo hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact small
  · exact a.ascii i lo lt

private theorem Text.reset (txt : Text d m) : Text d (Isa.upd (Isa.upd m 5000 0) 5001 0) := by
  have same (i : Nat) (lo : d.base ≤ i) : Isa.upd (Isa.upd m 5000 0) 5001 0 i = m i := by
    have := d.floor
    rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
  have := d.first
  have := d.second
  exact ⟨(same _ (by omega)).trans txt.imports,(same _ (by omega)).trans txt.localEnd,
    fun i lo hi => by rw [same i lo]; exact txt.ascii i lo hi⟩

private theorem start (root : RootEntry) (txt : Text d s.mem) (count : s.mem 524285 = 0)
    (base : s.mem 5006 = d.base) (first : s.regs R.root = d.root) (last : s.regs R.p = d.last) :
    Guard B.begin s := by
  have := d.second
  have := d.cap
  refine .either (by mod_bounds) .halt ?_
  iterate 4 refine .assign trivial ?_
  iterate 2 refine .store (by mod_bounds) ?_
  iterate 3 refine .assign trivial ?_
  exact .label (root (d := d) ⟨txt.reset,rfl,base,count,last,first,Nat.le_of_eq first.symm,
    Nat.le_trans (Nat.le_of_eq first) d.second,rfl,rfl,rfl,rfl⟩)

private theorem second (root : RootEntry) (a : Scan s.mem (s.regs R.p) (s.regs R.root))
    (room : s.regs R.p < s.mem 5007) (nul : s.mem (s.regs R.p) = 0) (live : s.regs R.root ≠ 0) :
    Guard B.begin s := by
  obtain ⟨first,last,zero⟩ := Or.resolve_left a.seen live
  have limits := a.placed
  unfold Placement at limits
  let region : Region := ⟨s.mem 5006,s.regs R.root,s.regs R.p,by omega,first,last,
    by omega,by omega,by omega⟩
  exact start (d := region) root ⟨zero,nul,a.ascii⟩ a.count rfl rfl rfl

private theorem span (root : RootEntry) (a : Scan s.mem (s.regs R.p) (s.regs R.root)) :
    Guard B.span s := by
  induction fuel : s.mem 5007 - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch (by mod_bounds) (fun _ => .halt) ?_
    intro below
    have room : s.regs R.p < s.mem 5007 := Nat.lt_of_not_ge (of_decide_eq_false below)
    have limits := a.placed
    unfold Placement at limits
    have more {t : St} (mem : t.mem = s.mem) (pos : t.regs R.p = s.regs R.p)
        (small : s.mem (s.regs R.p) ≤ 127) (seen : Seen s.mem (s.regs R.p+1) (t.regs R.root)) :
        Guard B.advance t := by
      refine .assign (by mod_bounds) (.jump (ih (t.mem 5007 - (t.regs R.p+1))
        (by rw [mem]; omega) ?_ rfl))
      change Scan t.mem (t.regs R.p+1) (t.regs R.root)
      rw [mem,pos]
      exact a.step small seen
    refine .assign (by mod_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_)
    · intro zero
      have nul : s.mem (s.regs R.p) = 0 := of_decide_eq_true zero
      refine .branch ⟨trivial,trivial⟩ (fun hit => second root a room nul (of_decide_eq_true hit)) ?_
      intro _
      exact .assign (by mod_bounds) (.jump (more rfl rfl (by omega)
        (.inr ⟨Nat.lt_succ_of_le a.lo,Nat.le_refl _,nul⟩)))
    · intro _
      refine .branch ⟨trivial,trivial⟩ (fun _ => .halt) ?_
      intro fits
      have small : s.mem (s.regs R.p) ≤ 127 := Nat.le_of_not_gt (of_decide_eq_false fits)
      have next : Seen s.mem (s.regs R.p+1) (s.regs R.root) :=
        Or.imp id (fun ⟨lo,hi,nul⟩ => ⟨lo,Nat.le_succ_of_le hi,nul⟩) a.seen
      have step : Guard B.advance (setReg s R.ch (s.mem (s.regs R.p))) := more rfl rfl small next
      exact .either ⟨trivial,trivial⟩ step (.either ⟨trivial,trivial⟩ .halt
        (.either ⟨trivial,trivial⟩ .halt (.label step)))

private theorem init (root : RootEntry) (count : s.mem 524285 = 0) (placed : Placement s.mem) :
    Guard B.init s := by
  refine .assign (by mod_bounds) (.assign trivial (.label (span root ?_)))
  exact ⟨count,placed,Nat.le_refl _,fun _ lo hi => False.elim (Nat.not_lt.mpr lo hi),.inl rfl⟩

theorem entry (root : RootEntry) : Guard B.entry s := by
  iterate 5 refine .store (by mod_bounds) ?_
  exact .either (by mod_bounds) (init root rfl (.inl ⟨rfl,rfl⟩))
    (.store (by mod_bounds) (.store (by mod_bounds) (.label (init root rfl (.inr ⟨rfl,rfl⟩)))))

end FormLang.Stage2.ModuleGuest.Safety
