import FormLang.Sys.KResidentReviewAccepted
import FormLang.Sys.KResidentReviewCut

namespace FormLang.Sys.KResident.Review
open KService KServiceSession

/-- Complete an approved prefix with a canonical stop and concatenate the
settlements for exactly the batches offered in that prefix. -/
theorem Approved.schedule {h s m as_ u n} (ok : Approved h s m as_ u n) :
    ∃ (bs : List Batch) (posts : Book) (input output : Bytes) (es : List Entry),
      as_.map Exchange.data = bs.map Batch.bytes ∧ Dialogue h s input output bs es u ∧
      apply? m (bs.flatMap Batch.submitted) posts = some (n, true) := by
  induction ok with
  | nil s m => exact ⟨[], [], _, _, [], rfl, .stop s, rfl⟩
  | cons turn settled _ ih =>
    obtain ⟨b, changes, valid, body, _, rfl, _, paid⟩ := round turn settled
    obtain ⟨bs, posts, input, output, es, offered, trace, rest⟩ := ih
    refine ⟨b :: bs, changes ++ posts, _, _, _, ?_, .turn valid trace, ?_⟩
    · simp only [List.map_cons, body, offered]
    · rw [List.flatMap_cons]
      exact apply_append paid rest

#print axioms Approved.schedule
end FormLang.Sys.KResident.Review
