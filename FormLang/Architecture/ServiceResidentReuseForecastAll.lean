import FormLang.Architecture.ServiceResidentReuseLedger

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Recorded approvals determine a full projected ledger. Taking every
forecast input in full witnesses a valid cut, without assuming delivery. -/
theorem forecast {p a ps z xs} (r : Recorded p a ps z xs) :
    ∃ es, ledger ps = some es ∧ Charged ps es := by
  induction r with
  | nil => exact ⟨[], rfl, .nil⟩
  | gap _ _ ih =>
    obtain ⟨es, eq, tail⟩ := ih
    exact ⟨es, eq, .gap _ tail⟩
  | @boot _ _ _ _ _ _ b paid _ ih =>
    obtain ⟨es, eq, tail⟩ := ih
    obtain ⟨_, _, _, _, _, t, start, _, _, _, v, _⟩ := paid
    have pred : Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some t := by
      rw [(start_iff.mp start).2.1, v.forecast]
    have cut : b.received t.input := ⟨t, [], pred, (List.append_nil _).symm⟩
    refine ⟨_, ?_, .boot cut tail⟩
    rw [ledger, pred, eq, Grant.issued v.run]
    rfl

#print axioms forecast

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
