import FormLang.Architecture.ServiceResidentReviewApply
import FormLang.Architecture.ServiceResidentGrant

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident Sys.KResident.Review

/-- Successful payments agree with the final session prediction for every owner. -/
theorem aligned {input output h bs es u m posts n} (s : Session input output h bs es u)
    (init : accounts m = h.accounts)
    (apply : apply? m (bs.flatMap Batch.submitted) posts = some (n, true)) (i : Nat) :
    (view n i).account = bank u.accounts i := by
  obtain ⟨log, trace, paid, frames⟩ := projected apply i
  have start : (view m i).account = bank h.accounts i := by rw [← init, bank_view]
  have lane := paid_lane (h := h) (bs := bs) start trace paid frames
  obtain ⟨fuel, epoch⟩ := s.history.accounting i
  rw [← start] at fuel epoch
  exact (exact_rows trace paid.no_loss (lane.matched s frames) fuel epoch).symm

#print axioms aligned
end FormLang.Architecture.ServiceResident.Grant
