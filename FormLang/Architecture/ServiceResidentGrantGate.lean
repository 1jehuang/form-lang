import FormLang.Architecture.ServiceResidentGrantRecords
import FormLang.Sys.KResidentStreamFraming

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- An unchanged predictor body determines the entire turn. -/
theorem unchanged {h s b data t} (ok : Batch.Valid h s b) (body : data = b.bytes)
    (out : Stream.step? h s data = some (.turn t)) : t = play s b := by
  have expected := (Stream.step?_turn_iff (h := h) (s := s) (bs := data) (t := play s b)).mpr
    ⟨b, ok, rfl, body⟩
  rw [expected] at out
  cases out
  rfl

/-- Different submissions cannot share a valid body, even at equal cost. -/
theorem altered {h s b c} (v : Batch.Valid h s b) (w : Batch.Valid h s c)
    (diff : b.submitted ≠ c.submitted) : b.bytes ≠ c.bytes := by
  intro eq
  have left := (readBatch_iff (bs := b.bytes) (rest := [])).mpr ⟨v, by simp⟩
  have right := (readBatch_iff (bs := b.bytes) (rest := [])).mpr
    ⟨w, by simp only [List.append_nil, eq]⟩
  rw [left] at right
  cases right
  exact diff rfl

/-- Project the linked job's ledger effects from the returned turn. -/
theorem posted {h s b data t e j} (ok : Batch.Valid h s b) (body : data = b.bytes)
    (out : Stream.step? h s data = some (.turn t)) (mem : e ∈ t.entries)
    (p : Reservation.job (bank s.accounts e.frame.owner) e.frame = some j) :
    e.post = j.after ∧ e.charge = price j.q ∧ Sys.KServiceLedger.tickets e.response = 1 ∧
    (e.response = .cancelled ↔ j.q.cancel = true) := by
  rw [unchanged ok body out] at mem
  exact record ok mem p

#print axioms unchanged
#print axioms altered
#print axioms posted
end FormLang.Architecture.ServiceResident.Grant
