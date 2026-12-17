import FormLang.Architecture.ServiceResidentTransmitOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Terminal wire, status and instruction limits for the fixed resident projection. -/
theorem Outcome.result {v st i out j ok ops t} (a : Outcome v st i out j ok ops t) :
    ops.length ≤ 35 ∧ (ok = true ↔ ops.length = 35) ∧
    (t.sent = out ++ Answer.record v ↔ ok = true) ∧
    i+ops.length+(if ok then 0 else 1) ≤ j ∧
    j ≤ i+1000000*(ops.length+(if ok then 0 else 1)) ∧
    (if ok then bill st i j ok ops.length = 8*(j-i)+209 ∧
      489 ≤ bill st i j ok ops.length ∧ bill st i j ok ops.length ≤ 280000209 ∧
      (bill st i j ok ops.length = 489 ↔ j = i+35)
    else 8 ≤ bill st i j ok ops.length ∧ bill st i j ok ops.length ≤ 280000205) := by
  obtain ⟨pref, full, lo, hi⟩ := sent a.walk
  have size := congrArg List.length pref
  simp only [Traffic.send, List.length_map, List.length_take, length] at size
  refine ⟨by omega, by simpa only [length] using full, ?_, lo, hi, bound a.walk⟩
  rw [a.wire, full]
  constructor
  · intro h
    have eq := congrArg List.length h
    simp only [List.length_append, List.length_take, length] at eq ⊢
    omega
  · intro h
    rw [h, List.take_length]

#print axioms Outcome.result

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
