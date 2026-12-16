import FormLang.Sys.KResidentReviewList

namespace FormLang.Sys.KResident.Review
open KServiceSession (Frame)

theorem apply_append {m fs xs n gs ys u} (a : apply? m fs xs = some (n, true))
    (b : apply? n gs ys = some (u, true)) :
    apply? m (fs ++ gs) (xs ++ ys) = some (u, true) := by
  induction fs generalizing m xs with
  | nil =>
    cases xs <;> simp [apply?] at a
    subst n
    exact b
  | cons f fs ih =>
    obtain ⟨v, zs, head, tail, rfl, hd, tl, bits⟩ := apply_split a
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp bits.symm
    exact apply_cons.mpr ⟨rfl, hd, ih tl⟩

theorem apply_cut {m fs gs xs n} (ok : apply? m (fs ++ gs) xs = some (n, true)) :
    ∃ as_ bs u, xs = as_ ++ bs ∧ apply? m fs as_ = some (u, true) ∧
      apply? u gs bs = some (n, true) := by
  induction fs generalizing m xs with
  | nil => exact ⟨[], xs, m, rfl, by simp [apply?], ok⟩
  | cons f fs ih =>
    rw [List.cons_append] at ok
    obtain ⟨v, zs, head, tail, rfl, hd, tl, bits⟩ := apply_split ok
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp bits.symm
    obtain ⟨as_, bs, u, rfl, a, b⟩ := ih tl
    exact ⟨(f.owner, v) :: as_, bs, u, rfl, apply_cons.mpr ⟨rfl, hd, a⟩, b⟩

end FormLang.Sys.KResident.Review
