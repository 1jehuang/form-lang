import FormLang.Stage2.ImportsGuestSafetyRules

/-! Final stores, missing-name batches and all resolver rejection edges.
The count is published only after the reached copy loop is safe. -/
namespace FormLang.Stage2.ImportsGuest.Safety
variable {s : St}

private theorem publish (s : St) : Guard B.publish s :=
  .store (by import_bounds) (.jump .halt)

theorem success (room : s.regs R.out ≤ 1835010) : Guard B.success s :=
  .store (by import_bounds) (.assign (by import_bounds) (.store (by import_bounds) (.jump (publish _))))

private theorem copyRequest (hi : s.regs R.requests ≤ 2636433)
    (lt : s.regs R.p < s.regs R.requests) (charge : s.regs R.out ≤ s.regs R.p) :
    Guard B.copy_request s := by
  induction fuel : s.regs R.requests - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .store (by import_bounds) (.assign (by import_bounds) (.assign (by import_bounds) ?_))
    refine .branch ⟨trivial,trivial⟩ ?_ (fun _ => .store (by import_bounds) (.label (publish _)))
    intro hit
    have next : s.regs R.p + 1 < s.regs R.requests := of_decide_eq_true hit
    exact ih (s.regs R.requests - (s.regs R.p + 1)) (by omega) hi next (Nat.succ_le_succ charge) rfl

private theorem batch (lo : 1850000 ≤ s.regs R.requests) (hi : s.regs R.requests ≤ 2636433)
    (ne : s.regs R.requests ≠ 1850000) : Guard B.batch s := by
  have lt : 1850000 < s.regs R.requests := by omega
  exact .assign trivial (.assign trivial (.label (copyRequest hi lt (show 1048576 ≤ 1850000 by decide))))

theorem finish (lo : 1850000 ≤ s.regs R.requests) (hi : s.regs R.requests ≤ 2636433)
    (room : s.regs R.out ≤ 1835009) : Guard B.finish s := by
  refine .branch ⟨trivial,trivial⟩ (fun hit => batch lo hi (of_decide_eq_true hit)) ?_
  intro _
  have next : s.regs R.out + 1 ≤ 1835010 := by omega
  refine .branch ⟨trivial,trivial⟩ (fun _ => success (by omega)) ?_
  exact fun _ => .store (by import_bounds) (.assign (by import_bounds) (.label (success next)))

theorem deep (lo : 1850000 ≤ s.regs R.requests) (hi : s.regs R.requests ≤ 2636433) :
    Guard B.deep s :=
  .branch ⟨trivial,trivial⟩ (fun hit => batch lo hi (of_decide_eq_true hit))
    (fun _ => .store (by import_bounds) (.label .halt))

theorem cycle (s : St) : Guard B.cycle s := .store (by import_bounds) (.jump .halt)

theorem badImport (s : St) : Guard B.bad_import s := .store (by import_bounds) (.jump .halt)

theorem badName (s : St) : Guard B.bad_name s :=
  .skip ⟨trivial,trivial⟩ (.label (badImport s))

end FormLang.Stage2.ImportsGuest.Safety
