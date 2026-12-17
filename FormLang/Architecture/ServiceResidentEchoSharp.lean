import FormLang.Architecture.ServiceResidentEchoSlow
import FormLang.Architecture.ServiceResidentEchoTapes
import FormLang.Architecture.ServiceResidentEchoImmediate
import FormLang.Architecture.ServiceResidentEchoSpine

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- At the same handoff, the two successful extremes, the two first-poll
failure modes and the latest possible refusal have actual execution paths.
The tapes are projected inputs; no availability is postulated. -/
theorem sharp (v : XSt) (out : List UInt8) (h : Ready (source v out)) :
    ∃ good bad : Status,
      (∃ t, Outcome v (fun _ => 1) good 0 0 out 17 17 true 284 t) ∧
      (∃ t, Outcome v slow good 0 0 out 17000000 17 true 136000175 t) ∧
      (∃ t, Outcome v (fun _ => 0x11) good 0 0 out 1 0 false 9 t) ∧
      (∃ t, Outcome v (fun _ => 0) good 0 0 out 1000000 0 false 8000004 t) ∧
      (∃ t, Outcome v slow bad 0 0 out 17000000 17 false 136000169 t) := by
  obtain ⟨good,bad,yes,pre,no⟩ := tapes (source v out)
  exact ⟨good, bad, (fastest (i := 0) yes).execute h, (slowest yes).execute h,
    (failed (st := fun _ => 0x11) (source v out) good 0 0 (by decide)).execute h,
    (stalled (source v out) good 0 0).execute h, (wrong pre no).execute h⟩

#print axioms sharp

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
