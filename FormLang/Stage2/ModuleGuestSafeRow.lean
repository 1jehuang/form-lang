import FormLang.Stage2.ModuleGuestSafeKeyword

/-! Common row scanner for the program, imported declarations and local
declarations. A NUL at the end of the current section suffices even if
more delimiters are encountered before that end. -/
namespace FormLang.Stage2.ModuleGuest.Safety

/-- The first word cannot dispatch as a rule. Only the program pass needs
to handle non-declarations after both import and mode tests. -/
def Leading (src : St) (bound : Nat) := ∀ {s : St}, Fixed src s →
  s.regs R.line ≤ s.regs R.stop → s.regs R.stop ≤ bound → s.regs R.line ≤ s.regs R.p →
  Guard B.declaration s ∧ (s.regs R.mode = 0 → Guard (B.first_test.drop 5) s)

variable {src s : St} {bound : Nat}

private theorem first (keep : Fixed src s) (lo : src.regs R.line ≤ s.regs R.stop)
    (hi : s.regs R.stop ≤ bound) (cap : bound ≤ 9286433)
    (ascii : ∀ i, src.regs R.line ≤ i → i < bound → src.mem i ≤ 127)
    (tail : Leading src bound) : Guard B.first s := by
  refine .assign trivial (.label (keyword keep keep.line rfl lo (Nat.le_trans hi cap)
    (fun i left right => ascii i left (Nat.lt_of_lt_of_le right hi)) ?_))
  intro t held start last pos _
  have same : t.regs R.start = t.regs R.line := start.trans held.line.symm
  obtain ⟨hit,body⟩ := tail held (by rw [held.line,last]; exact lo) (by rwa [last])
    (by rwa [held.line])
  refine .no ⟨trivial,trivial⟩ (decide_eq_false (fun ne => ne same)) ?_
  iterate 2 refine .either ⟨trivial,trivial⟩ hit ?_
  refine .either ⟨trivial,trivial⟩ .bad_import (.branch ⟨trivial,trivial⟩ (fun _ => .invalid) ?_)
  intro root
  have zero : ¬ t.regs R.mode ≠ 0 := of_decide_eq_false root
  exact body (by omega)

private theorem scan (keep : Fixed src s) (lo : src.regs R.line ≤ s.regs R.stop)
    (hi : s.regs R.stop ≤ bound) (cap : bound ≤ 9286433) (nul : src.mem bound = 0)
    (ascii : ∀ i, src.regs R.line ≤ i → i < bound → src.mem i ≤ 127)
    (tail : Leading src bound) : Guard B.scan s := by
  induction fuel : bound - s.regs R.stop using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have hit := first keep lo hi cap ascii tail
    refine .branch (by mod_bounds) (fun _ => hit) ?_
    intro live
    have ne : s.mem (s.regs R.stop) ≠ 0 := of_decide_eq_false live
    have lt : s.regs R.stop < bound := Nat.lt_of_le_of_ne hi (by
      intro eq
      rw [keep.mem,eq] at ne
      exact ne nul)
    refine .either (by mod_bounds) hit (.assign (by mod_bounds) (.jump ?_))
    exact ih (bound - (s.regs R.stop+1)) (by omega) keep (Nat.le_succ_of_le lo) lt rfl

theorem row (hi : s.regs R.line ≤ bound) (cap : bound ≤ 9286433) (nul : s.mem bound = 0)
    (ascii : ∀ i, s.regs R.line ≤ i → i < bound → s.mem i ≤ 127)
    (done : Guard B.section_done s) (tail : Leading s bound) : Guard B.row s :=
  .either (by mod_bounds) done (.assign trivial (.label (scan (Stable.refl s) (Nat.le_refl _)
    hi cap nul ascii tail)))

/-- The cursor can advance past a row delimiter only when strictly before
its section's terminal NUL. -/
theorem line_done (hi : s.regs R.stop ≤ bound) (cap : bound ≤ 9286433) (nul : s.mem bound = 0)
    (done : Guard B.section_done (setReg s R.line (s.regs R.stop)))
    (more : s.regs R.stop < bound → Guard B.row
      (setReg (setReg s R.line (s.regs R.stop)) R.line (s.regs R.stop+1))) : Guard B.next s := by
  refine .assign trivial (.branch (by mod_bounds) (fun _ => done) ?_)
  intro live
  have ne : s.mem (s.regs R.stop) ≠ 0 := of_decide_eq_false live
  have lt : s.regs R.stop < bound := Nat.lt_of_le_of_ne hi (by intro eq; rw [eq] at ne; exact ne nul)
  exact .assign (by mod_bounds) (.jump (more lt))

end FormLang.Stage2.ModuleGuest.Safety
