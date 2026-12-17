import FormLang.Stage2.RegisterGuestPassSymbols

/-!
# The `slot` loop of the running assembler

A requested number of iterations is realized by actual guarded stores and
back edges, stopping at the next guard or at `reserved` exactly when the
counter runs out. This also describes the prefix left by a capacity fault.
-/
namespace FormLang.Stage2.RegisterGuest.Pass
open SelfHost SelfHost.Stage1

/-- Four consecutive stores are used by both `record` and `slot`. -/
def put4 (s : St) (p a b c d : Nat) : St :=
  store (store (store (store s p a) (p+1) b) (p+2) c) (p+3) d

theorem put4_at (s : St) (p a b c d : Nat) : At (put4 s p a b c d).mem p [a,b,c,d] := by
  simp [At_cons, put4, store, Isa.upd]

theorem put4_frame (s : St) (p a b c d i : Nat) (outside : i < p ∨ p+4 ≤ i) :
    (put4 s p a b c d).mem i = s.mem i := by
  simp only [put4, store, Isa.upd]
  repeat rw [ite_eq_right (by omega)]

theorem fences_add (a b : Nat) : fences (a+b) = fences a ++ fences b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, fences_succ, ih, fences_succ, List.append_assoc]

structure SlotPost (s t : St) (k : Nat) : Prop where
  pc : t.regs R.pc = s.regs R.pc + 4*k
  link : t.regs R.link = s.regs R.link - k
  regs : ∀ r, r ≠ R.pc → r ≠ R.link → t.regs r = s.regs r
  code : At t.mem (s.regs R.pc) (fences k)
  same : ∀ i, i < s.regs R.pc ∨ s.regs R.pc + 4*k ≤ i → t.mem i = s.mem i

variable {s t u : St} {a b : Nat}

theorem SlotPost.empty (s : St) : SlotPost s s 0 :=
  ⟨rfl, rfl, fun _ _ _ => rfl, At_nil _ _, fun _ _ => rfl⟩

theorem SlotPost.append (pre : SlotPost s t a) (post : SlotPost t u b) :
    SlotPost s u (a+b) := by
  have pc := pre.pc
  refine ⟨by rw [post.pc, pc]; omega, by rw [post.link, pre.link]; omega,
    fun r x y => (post.regs r x y).trans (pre.regs r x y), ?_, ?_⟩
  · rw [fences_add, At_append, fences_length, ← pc]
    refine ⟨At_frame pre.code ?_, post.code⟩
    intro i _ hi
    rw [fences_length] at hi
    exact post.same i (.inl (by omega))
  · intro i away
    exact (post.same i (by omega)).trans (pre.same i (by omega))

private def advance (s : St) : St :=
  let t := put4 s (s.regs R.pc) 5 0 0 0
  let t := setReg t R.pc (s.regs R.pc + 4)
  setReg t R.link (s.regs R.link - 1)

private theorem one (s : St) : SlotPost s (advance s) 1 := by
  refine ⟨rfl, rfl, ?_, put4_at _ _ _ _ _ _, put4_frame _ _ _ _ _ _⟩
  intro r p l
  simp [advance, setReg, put4, store, p, l]

private theorem tick (room : s.regs R.pc < 75536) :
    Run B.slot s (if s.regs R.link - 1 = 0 then B.reserved else B.slot) (advance s) := by
  refine Run.no (decide_eq_false (Nat.not_le.mpr room)) ?_
  iterate 4 refine Run.store ?_
  iterate 2 refine Run.assign ?_
  split
  · rename_i h
    exact Run.no (decide_eq_false (not_not_intro h)) Run.refl
  · rename_i h
    exact Run.yes (l := .slot) (decide_eq_true h) Run.refl

theorem slot_run (k : Nat) (positive : 0 < s.regs R.link) (le : k ≤ s.regs R.link)
    (room : ∀ j, j < k → s.regs R.pc + 4*j < 75536) :
    ∃ t, Run B.slot s (if k = s.regs R.link then B.reserved else B.slot) t ∧ SlotPost s t k := by
  induction k with
  | zero =>
    rw [ite_eq_right (Nat.ne_of_lt positive)]
    exact ⟨s, Run.refl, .empty s⟩
  | succ k ih =>
    obtain ⟨t, run, out⟩ := ih (by omega) (fun j lo => room j (by omega))
    rw [ite_eq_right (show k ≠ s.regs R.link by omega)] at run
    have free : t.regs R.pc < 75536 := out.pc ▸ room k (by omega)
    have edge := tick free
    have left := out.link
    have eq : (t.regs R.link - 1 = 0) = (k+1 = s.regs R.link) := propext (by omega)
    simp only [eq] at edge
    exact ⟨_, run.trans edge, out.append (one _)⟩

theorem slot_full (positive : 0 < s.regs R.link)
    (room : s.regs R.pc + 4*(s.regs R.link-1) < 75536) :
    ∃ t, Run B.slot s B.reserved t ∧ SlotPost s t (s.regs R.link) := by
  simpa only [ite_true] using slot_run _ positive (Nat.le_refl _) (by intros; omega)

/-- `k` counts completed stores of entire rows, not the overflowing
    attempt. In particular no partial row is written on that attempt. -/
theorem slot_over (positive : 0 < s.regs R.link)
    (over : 75536 ≤ s.regs R.pc + 4*(s.regs R.link-1)) :
    ∃ k t, Run B.slot s B.halt t ∧ SlotPost s t k ∧ k < s.regs R.link ∧ 75536 ≤ t.regs R.pc := by
  let k := (75536 - s.regs R.pc + 3) / 4
  have short : k < s.regs R.link := by unfold k; omega
  obtain ⟨t, run, out⟩ := slot_run k positive (Nat.le_of_lt short)
    (by unfold k; intros; omega)
  rw [ite_eq_right (Nat.ne_of_lt short)] at run
  have full : 75536 ≤ t.regs R.pc := by rw [out.pc]; unfold k; omega
  exact ⟨_, _, run.trans (Run.yes (l := .halt) (decide_eq_true full) Run.refl), out, short, full⟩

end FormLang.Stage2.RegisterGuest.Pass
