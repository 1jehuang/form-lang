import FormLang.Sys.KResidentReviewAccepted

/-! Logical book and individual message bounds for arbitrary approved prefixes. -/
namespace FormLang.Sys.KResident.Review

theorem Approved.small {h s m as_ u n} (ok : Approved h s m as_ u n) (a : Small m) : Small n := by
  induction ok with
  | nil => exact a
  | cons turn settled _ ih =>
    obtain ⟨_, _, _, _, _, _, rows, applied⟩ := round turn settled
    exact ih (apply_small applied a (decoded_small rows).bound)

theorem Approved.sizes {h s m as_ u n} (ok : Approved h s m as_ u n)
    (a : Exchange) (ha : a ∈ as_) :
    a.data.length ≤ 4322 ∧ a.retained = a.data ∧ a.rows.length ≤ 528 := by
  induction ok with
  | nil => contradiction
  | cons turn settled _ ih =>
    rcases List.mem_cons.mp ha with rfl | rest
    · obtain ⟨_, _, _, _, copy, _, rows, _⟩ := round turn settled
      exact ⟨Stream.step?_bounded turn, copy, bounded rows⟩
    · exact ih rest

theorem Approved.equal {h s m as_ u n} (ok : Approved h s m as_ u n) :
    as_.map Exchange.retained = as_.map Exchange.data := by
  exact List.map_congr_left fun a ha => (ok.sizes a ha).2.1

#print axioms Approved.small
#print axioms Approved.equal
#print axioms Approved.sizes
end FormLang.Sys.KResident.Review
