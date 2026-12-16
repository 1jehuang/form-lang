import FormLang.Sys.KResidentReviewAccepted

namespace FormLang.Sys.KResident.Review

theorem Approved.append {h s m as_ u n bs v p}
    (a : Approved h s m as_ u n) (b : Approved h u n bs v p) :
    Approved h s m (as_ ++ bs) v p := by
  induction a with
  | nil => exact b
  | cons turn settled _ ih => exact .cons turn settled (ih b)

theorem Approved.split {h s m as_ bs v p}
    (ok : Approved h s m (as_ ++ bs) v p) :
    ∃ u n, Approved h s m as_ u n ∧ Approved h u n bs v p := by
  induction as_ generalizing s m with
  | nil => exact ⟨s, m, .nil s m, ok⟩
  | cons a rest ih =>
    cases ok with
    | cons turn settled more =>
      obtain ⟨u, n, left, right⟩ := ih more
      exact ⟨u, n, .cons turn settled left, right⟩

theorem Approved.unique {h s m as_ u n v p}
    (p1 : Approved h s m as_ u n) (p2 : Approved h s m as_ v p) :
    u = v ∧ n = p := by
  induction p1 with
  | nil => cases p2; exact ⟨rfl, rfl⟩
  | cons turn settled _ ih =>
    cases p2 with
    | cons turn' settled' more =>
      rw [turn] at turn'
      rw [settled] at settled'
      cases turn'
      cases settled'
      exact ih more

#print axioms Approved.append
#print axioms Approved.split
#print axioms Approved.unique
end FormLang.Sys.KResident.Review
