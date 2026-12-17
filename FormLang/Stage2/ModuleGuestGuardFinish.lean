import FormLang.Stage2.ModuleGuestSafeRules

/-! The final two copies use the single combined budget test at `finish`.
The text loop tests its cursor after copying. Even with no relation between
names and terms, one extra word on that path is still inside guest RAM. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {s : St}

private theorem publish : Guard B.publish s :=
  .store (by mod_bounds) (.store (by mod_bounds) (.jump .halt))

private theorem emit_text (hi : s.regs R.terms < 3700000) (pos : s.regs R.p ≤ s.regs R.terms)
    (room : s.regs R.out + (s.regs R.terms - s.regs R.p) + 1 ≤ 2097152) :
    Guard B.emit_text s := by
  induction fuel : s.regs R.terms - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds)
      (.branch ⟨trivial,trivial⟩ ?_ ?_)))
    · intro more
      have lt : s.regs R.p + 1 < s.regs R.terms := of_decide_eq_true more
      have cost : s.regs R.out + 1 + (s.regs R.terms - (s.regs R.p + 1)) + 1 ≤ 2097152 := by omega
      exact ih (s.regs R.terms - (s.regs R.p + 1)) (by omega) hi (Nat.le_of_lt lt) cost rfl
    · exact fun _ => .store (by mod_bounds) (.assign (by mod_bounds) (.label publish))

private theorem emit_names (hi : s.regs R.names < 2900000) (pos : s.regs R.p < s.regs R.names)
    (terms : 2900000 ≤ s.regs R.terms ∧ s.regs R.terms < 3700000)
    (room : s.regs R.out + (s.regs R.names - s.regs R.p) + (s.regs R.terms - 2900000) + 2 ≤
      2097152) : Guard B.emit_names s := by
  induction fuel : s.regs R.names - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds)
      (.branch ⟨trivial,trivial⟩ ?_ ?_)))
    · intro more
      have lt : s.regs R.p + 1 < s.regs R.names := of_decide_eq_true more
      have cost : s.regs R.out + 1 + (s.regs R.names - (s.regs R.p + 1)) +
          (s.regs R.terms - 2900000) + 2 ≤ 2097152 := by omega
      exact ih (s.regs R.names - (s.regs R.p + 1)) (by omega) hi lt terms cost rfl
    · have cost : s.regs R.out + 1 + 1 + (s.regs R.terms - 2900000) + 1 ≤ 2097152 := by omega
      exact fun _ => .store (by mod_bounds) (.assign (by mod_bounds) (.assign trivial
        (.label (emit_text terms.2 terms.1 cost))))

theorem finish (out : 1048576 ≤ s.regs R.out ∧ s.regs R.out ≤ 2097152)
    (names : 2100000 ≤ s.regs R.names ∧ s.regs R.names < 2900000)
    (terms : 2900000 ≤ s.regs R.terms ∧ s.regs R.terms < 3700000) : Guard B.finish s := by
  refine .branch ⟨trivial,trivial⟩ (fun _ => publish) ?_
  intro nonempty
  have ne : s.regs R.names ≠ 2100000 := of_decide_eq_false nonempty
  refine .branch (by mod_bounds) (fun _ => .bounds) ?_
  intro fits
  have cap : ¬ s.regs R.out + s.regs R.names - 2100000 + s.regs R.terms - 2900000 + 3 >
      2097152 := of_decide_eq_false fits
  have pos : 2100000 < s.regs R.names := by omega
  have cost : s.regs R.out + 1 + (s.regs R.names - 2100000) + (s.regs R.terms - 2900000) + 2 ≤
      2097152 := by omega
  exact .store (by mod_bounds) (.assign (by mod_bounds) (.assign trivial
    (.label (emit_names names.2 pos terms cost))))

end FormLang.Stage2.ModuleGuest.Safety
