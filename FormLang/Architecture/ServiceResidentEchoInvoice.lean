import FormLang.Architecture.ServiceResidentEchoPrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open Transmit (Slot)

/-- Charge each reply and its confirmation once in the fixed 64-bit resident projection.
The two upper bounds use saturation and the actual status cursor respectively. -/
theorem invoice {ram origin f h b bs t u n st d j y v z rs xs a k slots ns}
    (r : Issue.Result ram origin f h b bs t u n st j y v z rs xs a k)
    (w : Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots)
    (rows : Rows ram f h.nonce st d j (Traffic.schedule h (b::bs)) t.entries xs slots ns) :
    let total := a+k+Answer.bill t.entries+(slots.map Slot.cost).sum+ns.sum
    total = Gate.price rs + Packet.bill t.entries + Issue.bill t.entries xs +
      ((t.entries.filterMap ServiceResidentCalls.work).map ServiceResident.price).sum +
      Answer.bill t.entries + (slots.map Slot.cost).sum + ns.sum ∧
    1806*(b::bs).length+k ≤ total ∧
    total ≤ 6656020119*(b::bs).length+k ∧
    total ≤ 20119*(b::bs).length+k+8*j := by
  obtain ⟨exactBill, lower, upper⟩ := Answer.invoice r
  refine ⟨congrArg (· + (slots.map Slot.cost).sum + ns.sum) exactBill, ?_⟩
  have count := congrArg List.length r.owners
  simp only [List.length_map] at count
  have rep := r.path.rounds.report (by decide)
  have service := rep.service
  have hits := rep.hits
  have scans := rep.scans
  simp only [List.length_map] at service scans
  have wire := rows.price w
  omega

#print axioms invoice
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
