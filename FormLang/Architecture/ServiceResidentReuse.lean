import FormLang.Architecture.ServiceResidentReuseForecastAll
import FormLang.Architecture.ServiceResidentReuseComplete

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- The records and full guest ledger are fixed before the first machine
image, CPU inputs or external-event plans are chosen. Each checked boot
here uses first-ready serial input, faithful readback and an actual wiped
successor. Other receive cuts remain covered by the underlying Audit. -/
theorem execute {p a ps z} (ok : replay p a ps = some z) :
    ∃ xs es, Audit p a ps z xs ∧ ledger ps = some es ∧ Linked p a xs z es ∧
      (es.map fun e => e.post.epoch).Pairwise (· < ·) ∧
      (abandoned p a ps).Sublist (xs.filterMap paid) ∧
      ∀ env i ram, ∃ m rs, Complete p env i a ram ps z m rs es := by
  obtain ⟨xs,audit⟩ := Restart.execute ok
  obtain ⟨es,log,charged⟩ := forecast audit.source
  have link := audit.prefixes es charged
  exact ⟨xs,es,audit,log,link,link.charged.2.2.2,missing audit.source,
    fun env i ram => (complete_iff p a ps z es env i ram).mpr ⟨ok,log⟩⟩

/-- Refused evidence cannot be made admissible by changing the controller
schedule, the initial byte map or the candidate ledger. -/
theorem rejected {p a ps} (bad : replay p a ps = none) {env i ram z m rs es} :
    ¬ Path p env i a ram ps z m rs es := by
  intro path
  cases bad.symm.trans path.replay_eq

#print axioms execute
#print axioms rejected

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
