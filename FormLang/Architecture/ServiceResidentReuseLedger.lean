import FormLang.Architecture.ServiceResidentReuseCharges

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Full principal ledger, computed from accepted predictor bytes only.
Malformed forecasts fail rather than contributing a fictional empty row. -/
def ledger : List Part → Option (List Entry)
  | [] => some []
  | .gap _ :: ps => ledger ps
  | .boot v :: ps => do
    let t ← Stream.predict? v.header (v.turns.map Exchange.data) [0,0]
    let es ← ledger ps
    return owned v.slot t.entries ++ es

theorem Path.ledger_eq {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es) :
    ledger ps = some es := by
  induction r with
  | nil => rfl
  | gap _ _ ih => exact ih
  | boot first _ ih =>
    obtain ⟨_,forecast,entries⟩ := first.forecast
    rw [ledger,forecast,ih,entries]
    rfl

#print axioms ledger
#print axioms Path.ledger_eq

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
