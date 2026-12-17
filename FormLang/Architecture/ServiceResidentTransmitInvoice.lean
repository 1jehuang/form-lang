import FormLang.Architecture.ServiceResidentTransmitRows

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Charge each chronological reply once in the fixed 64-bit resident projection.
The two upper bounds use saturation and the actual status cursor respectively. -/
theorem invoice {ram origin f h b bs t u n st j y v z rs xs a k slots}
    (r : Issue.Result ram origin f h b bs t u n st j y v z rs xs a k)
    (w : Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots) :
    let total := a+k+Answer.bill t.entries+(slots.map Slot.cost).sum
    total = Gate.price rs + Packet.bill t.entries + Issue.bill t.entries xs +
      ((t.entries.filterMap ServiceResidentCalls.work).map ServiceResident.price).sum +
      Answer.bill t.entries + (slots.map Slot.cost).sum ∧
    1522*(b::bs).length+k ≤ total ∧
    total ≤ 4480017319*(b::bs).length+k ∧
    total ≤ 17319*(b::bs).length+k+8*j := by
  obtain ⟨exactBill, lower, upper⟩ := Answer.invoice r
  refine ⟨congrArg (· + (slots.map Slot.cost).sum) exactBill, ?_⟩
  have count := congrArg List.length r.owners
  simp only [List.length_map] at count
  have rep := r.path.rounds.report (by decide)
  have service := rep.service
  have hits := rep.hits
  have scans := rep.scans
  simp only [List.length_map] at service scans
  have wire := w.price
  omega

#print axioms invoice
end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
