import FormLang.Architecture.ServiceResidentIssueBilled

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open ServiceResidentCalls (work)

/-- The fixed 64-bit resident projection charges exactly the issued work,
    and each issued program fits the 256-byte limit. -/
theorem Sweep.invoice {ram f nonce last x cs es z xs ops a k}
    (s : Sweep ram f nonce last x cs es z xs ops a k) :
    k = ((es.filterMap work).map ServiceResident.price).sum ∧
      ∀ q ∈ es.filterMap work, q.code.length ≤ 256 := by
  refine ⟨s.billed.trans (ServiceResident.billed_total es), ?_⟩
  induction s with
  | idle => simp
  | hit _ _ _ _ _ d _ ih =>
    obtain ⟨_, _, delivery⟩ := d.projected
    intro q h
    obtain ⟨e, mem, selected⟩ := List.mem_filterMap.mp h
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (ServiceResident.delivery_price delivery).2 q (by simp [selected])
    · exact ih q (List.mem_filterMap.mpr ⟨e, tail, selected⟩)

#print axioms Sweep.invoice

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
