import FormLang.Stage2.SimdGuestSafetyTables

/-! Safety starts with the six count checks in the actual source. The
checked group field and the three lengths suffice to start the invariant.
Neither an accepted packet nor zero-initialized scratch is needed here. -/
namespace FormLang.Stage2.SimdGuest.Safety

variable {s : St}

private theorem markers (image : s.regs R.image ≤ 8900000)
    (plan : s.regs R.plan ≤ s.regs R.image) (start : s.regs R.image ≤ s.regs R.body)
    (len : s.regs R.body ≤ s.regs R.image + 65536) (body : s.regs R.body ≤ s.regs R.end)
    (stop : s.regs R.end ≤ 8900000) (span : s.regs R.end ≤ s.regs R.body + 241664)
    (table : s.regs R.table ≤ 8900000) : Guard B.markers s := by
  iterate 4 refine .skip (by simd_bounds) ?_
  refine .assign (by simd_bounds) (.skip ⟨trivial,trivial⟩ (.check ⟨trivial,trivial⟩ ?_))
  intro hit
  exact setup ⟨⟨image,body,stop,span,table,Nat.le_of_not_lt (of_decide_eq_false hit)⟩,
    plan,start,len⟩

private theorem pointers (plan : s.regs R.plan = 8500003) (plans : s.mem 8500000 ≤ 65536)
    (isa : s.mem 8500001 ≤ 65536) (nonempty : 2 ≤ s.mem 8500002)
    (payload : s.mem 8500002 ≤ 241664) : Guard B.pointers s := by
  let image := s.regs R.plan + s.mem 8500000
  let body := image + s.mem 8500001
  let stop := body + s.mem 8500002 - 1
  have image_bound : image ≤ 8900000 := by unfold image; omega
  have body_bound : body ≤ image + 65536 := by unfold body; omega
  have last : body ≤ stop := by unfold stop; omega
  have space : stop + 1 ≤ 8900000 := by unfold stop body image; omega
  have span : stop ≤ body + 241664 := by unfold stop; omega
  refine .assign ⟨trivial,⟨trivial,by simd_bounds⟩,?_⟩ ?_
  · exact Nat.lt_of_le_of_lt image_bound (by decide)
  refine .assign ⟨trivial,⟨trivial,by simd_bounds⟩,?_⟩ ?_
  · change body < 2^64; omega
  refine .assign ⟨⟨trivial,⟨trivial,by simd_bounds⟩,?_⟩,trivial⟩ ?_
  · change body + s.mem 8500002 < 2^64; omega
  refine .assign ⟨trivial,trivial,Nat.lt_of_le_of_lt space (by decide)⟩ ?_
  exact markers image_bound (Nat.le_add_right _ _) (Nat.le_add_right _ _) body_bound last
    (Nat.le_trans (Nat.le_succ _) space) span space

private theorem counts (plan : s.regs R.plan = 8500003) : Guard
    (B.entry.drop 4) s := by
  refine .skip (by simd_bounds) (.check (by simd_bounds) (fun plans =>
    .skip (by simd_bounds) (.check (by simd_bounds) (fun isa =>
    .check (by simd_bounds) (fun lo => .check (by simd_bounds) (fun hi => ?_))))))
  exact pointers plan (Nat.le_of_not_lt (of_decide_eq_false plans))
    (Nat.le_of_not_lt (of_decide_eq_false isa)) (Nat.le_of_not_lt (of_decide_eq_false lo))
    (Nat.le_of_not_lt (of_decide_eq_false hi))

theorem entry (s : St) : Guard B.entry s := by
  iterate 3 refine .store (by simd_bounds) ?_
  exact .assign trivial (counts rfl)

end FormLang.Stage2.SimdGuest.Safety
