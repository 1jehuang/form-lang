import FormLang.Sys.KFork

/-! Private arena clone. All arguments and bounds are word indices relative to GP.
The kernel selects the two authorized intervals. No end is computed by adding
untrusted arguments, and no load or store precedes the last guard. -/
namespace FormLang.Sys.KClone
open Isa Examples

def Valid (cap dst src n de se : Nat) : Prop :=
  de ≤ cap ∧ se ≤ cap ∧ dst + n ≤ de ∧ src + n ≤ se ∧ (de ≤ src ∨ se ≤ dst)

abbrev accepts (cap : Nat) (s : MSt) :=
  Valid cap (s.regs 0) (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 4)

-- Separate malformed-range checks matter even when n = 0. Final two
-- subtractions compute min(de-src, se-dst) using saturating differences.
private def checks (cap : Nat) : Stmt :=
  .seq (.basic (.li 5 cap)) <|
  .seq (.basic (.sub 16 3 5)) <|
  .seq (.basic (.sub 17 4 5)) <|
  .seq (.basic (.sub 18 0 3)) <|
  .seq (.basic (.sub 19 1 4)) <|
  .seq (.basic (.sub 20 3 0)) <|
  .seq (.basic (.sub 20 2 20)) <|
  .seq (.basic (.sub 21 4 1)) <|
  .seq (.basic (.sub 21 2 21)) <|
  .seq (.basic (.sub 3 3 1)) <|
  .seq (.basic (.sub 4 4 0)) <|
  .seq (.basic (.sub 5 3 4)) (.basic (.sub 5 3 5))

private def copy : Stmt := .seq (gen bulkCopy) (.basic (.li 16 1))
private def gate : List Nat → Stmt
  | [] => copy
  | r :: rs => .ifz r (gate rs) (.basic (.li 16 0))
private def flags := [16,17,18,19,20,21,5]

/-- Statement witness for `scripts/kclone/Clone.form.in`. The result is in r16. -/
def clone (cap : Nat) : Stmt := .seq (checks cap) (gate flags)

abbrev code (cap : Nat) := compile (clone cap)

private def clear (s : MSt) : List Nat → Prop
  | [] => True
  | r :: rs => s.regs r = 0 ∧ clear s rs

private theorem checked (cap : Nat) (s : MSt) :
    let t := srun (checks cap) s
    t.mem = s.mem ∧ t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧
      (clear t flags ↔ accepts cap s) := by
  simp [checks, srun, execB, upd, flags, clear, accepts, Valid,
    Nat.sub_sub_eq_min, Nat.min_eq_zero_iff, Nat.sub_eq_zero_iff_le]
  omega

private theorem pass (s t : MSt) (rs : List Nat) (h : clear s rs)
    (e : ∃ c, Eval copy s t c) : ∃ c, Eval (gate rs) s t c := by
  induction rs with
  | nil => exact e
  | cons r rs ih =>
    obtain ⟨a,b⟩ := h
    obtain ⟨_,run⟩ := ih b
    exact ⟨_, .ifz_z a run⟩

private theorem reject (s : MSt) (rs : List Nat) (h : ¬ clear s rs) :
    ∃ t c, Eval (gate rs) s t c ∧ t.regs 16 = 0 ∧ t.mem = s.mem ∧
      c.get .load = 0 ∧ c.get .store = 0 := by
  induction rs with
  | nil => exact absurd trivial h
  | cons r rs ih =>
    by_cases z : s.regs r = 0
    · obtain ⟨t,c,e,p,m,l,w⟩ := ih (fun a => h ⟨z,a⟩)
      exact ⟨t,_,.ifz_z z e,p,m,by change 0 + c.get .load = 0; omega,
        by change 0 + c.get .store = 0; omega⟩
    · exact ⟨_,_,.ifz_nz z .basic,rfl,rfl,rfl,rfl⟩

def Result (cap : Nat) (s t : MSt) : Prop :=
  (accepts cap s ∧ t.regs 16 = 1 ∧
    (∀ k, k < s.regs 2 → t.mem (s.regs 0 + k) = s.mem (s.regs 1 + k)) ∧
    (∀ j, ¬ (s.regs 0 ≤ j ∧ j < s.regs 0 + s.regs 2) → t.mem j = s.mem j)) ∨
  (¬ accepts cap s ∧ t.regs 16 = 0 ∧ t.mem = s.mem)

theorem clone_spec (cap : Nat) (s : MSt) :
    ∃ t c, Eval (clone cap) s t c ∧ Result cap s t := by
  let u := srun (checks cap) s
  obtain ⟨m,d,b,n,ok⟩ := checked cap s
  have pre := straight_eval (checks cap) rfl s
  suffices ∃ t c, Eval (gate flags) u t c ∧ Result cap s t by
    obtain ⟨t,c,e,p⟩ := this
    exact ⟨_,_,.seq pre e,p⟩
  by_cases h : accepts cap s
  · have dis : KSnapshot.Disj (s.regs 1) (s.regs 0) (s.regs 2) := by
      unfold accepts Valid at h
      unfold KSnapshot.Disj
      omega
    obtain ⟨v,e,a,f⟩ := KSnapshot.freeze_spec u _ _ _ d b n dis
    let t := execB (.li 16 1) v
    obtain ⟨c,run⟩ := pass u t flags (ok.mpr h) ⟨_,.seq e .basic⟩
    change u.mem = s.mem at m
    rw [m] at a f
    exact ⟨t,c,run,.inl ⟨h,rfl,a,f⟩⟩
  · obtain ⟨t,c,e,z,f,_⟩ := reject u flags (mt ok.mp h)
    exact ⟨t,c,e,.inr ⟨h,z,f.trans m⟩⟩

theorem total (cap : Nat) (s : MSt) :
    ∃ t c, Steps (code cap) 0 s (code cap).length t c ∧ Result cap s t := by
  obtain ⟨t,c,e,h⟩ := clone_spec cap s
  exact ⟨t,c,compile_run e,h⟩

theorem contract {cap s t c} (run : Steps (code cap) 0 s (code cap).length t c) :
    Result cap s t := by
  obtain ⟨u,d,e,h⟩ := total cap s
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) run e
  exact h

/-- Rejection does not even read the arena. Wrapper stack traffic is outside the ISA. -/
theorem no_access {cap s t c} (run : Steps (code cap) 0 s (code cap).length t c)
    (bad : ¬ accepts cap s) : c.get .load = 0 ∧ c.get .store = 0 := by
  obtain ⟨_,_,_,_,ok⟩ := checked cap s
  obtain ⟨u,b,e,_,_,l,w⟩ := reject _ flags (mt ok.mp bad)
  have ev : Eval (clone cap) s u (scost (checks cap) + b) :=
    .seq (straight_eval _ rfl s) e
  obtain ⟨rfl,rfl⟩ := machine_eq_source ev run
  change 0 + b.get .load = 0 ∧ 0 + b.get .store = 0
  omega

/-- The whole parent arena (including its unused tail) is preserved. -/
theorem parent {cap s t c} (run : Steps (code cap) 0 s (code cap).length t c)
    {j} (lo : s.regs 1 ≤ j) (hi : j < s.regs 4) : t.mem j = s.mem j := by
  rcases contract run with ⟨h,_,_,f⟩ | ⟨_,_,f⟩
  · unfold accepts Valid at h
    exact f j (by omega)
  · rw [f]

/-- Each iteration's two effective addresses (through the last byte) and
both postincrements fit, assuming the emitted GP and capacity fit. -/
theorem addresses {cap s t c} (run : Steps (code cap) 0 s (code cap).length t c)
    (success : t.regs 16 = 1) {gp : Nat} (window : gp + 8 * cap ≤ 2^64)
    {i : Nat} (hi : i < s.regs 2) :
    s.regs 0 + i + 1 ≤ s.regs 3 ∧ s.regs 1 + i + 1 ≤ s.regs 4 ∧
    gp + 8 * (s.regs 0 + i) + 7 < 2^64 ∧ gp + 8 * (s.regs 1 + i) + 7 < 2^64 := by
  rcases contract run with ⟨h,_⟩ | ⟨_,z,_⟩
  · unfold accepts Valid at h
    omega
  · omega

/-- Split a KFork record at hp. For a fitting request the private-arena ABI
agrees with forkProg everywhere except the allocator cursor, which stays
caller-owned. In particular the original parent and copied child agree. -/
theorem fork_agreement (f s : MSt) (cap n : Nat)
    (mem : s.mem = f.mem) (len : s.regs 2 = n)
    (src : s.regs 1 = f.mem (f.regs 0)) (dst : s.regs 0 = f.mem (f.regs 0 + 2))
    (se : s.regs 4 = s.regs 0) (de : s.regs 3 = f.mem (f.regs 0 + 1))
    (layout : f.regs 0 + 2 < s.regs 1) (used : s.regs 1 + n ≤ s.regs 0)
    (fit : s.regs 0 + n ≤ s.regs 3) (bound : s.regs 3 ≤ cap) :
    ∃ u t a b, Eval (KFork.forkProg n) f u a ∧
      Steps (code cap) 0 s (code cap).length t b ∧ t.regs 16 = 1 ∧
      u.mem (f.regs 0 + 2) = s.regs 0 + n ∧ t.mem (f.regs 0 + 2) = s.regs 0 ∧
      ∀ j, j ≠ f.regs 0 + 2 → t.mem j = u.mem j := by
  obtain ⟨u,ef,copyF,parentF,bump,frameF⟩ := KFork.forkProg_ok n f (by omega)
    (by omega) (by omega) (f.regs 0) (s.regs 1) (s.regs 0) rfl src dst
  obtain ⟨t,b,e,h⟩ := total cap s
  rcases h with ⟨_,ok,a,g⟩ | ⟨bad,_⟩
  · refine ⟨u,t,_,b,ef,e,ok,bump,?_,?_⟩
    · rw [g _ (by omega),mem,← dst]
    intro j hj
    by_cases inside : s.regs 0 ≤ j ∧ j < s.regs 0 + n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le inside.1
      rw [a k (by omega),mem,copyF k (by omega),parentF k (by omega)]
    · rw [g j (by omega),mem,frameF j hj inside]
  · exact absurd (by unfold accepts Valid; omega) bad

end FormLang.Sys.KClone
