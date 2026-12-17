import FormLang.Architecture.ServiceResidentBurstReport

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)

/-- Only the combined device request stream must match, not the guest schedules. -/
theorem Report.compare {ram ram' pulses pulses' answers answers' a a' h h' ps qs y z ds es}
    (left : Report ram pulses answers a h ps y ds)
    (right : Report ram' pulses' answers' a' h' qs z es)
    (outside : Alike ram ram')
    (same : Fence.requests pulses ++ requests ps = Fence.requests pulses' ++ requests qs) :
    answers ++ ds = answers' ++ es ∧ Alike (bytes y) (bytes z) := by
  have ext := left.outside
  rw [same] at ext
  obtain ⟨agree, replies, _⟩ := outside.traffic (Fence.requests pulses' ++ requests qs)
  constructor
  · rw [left.replies, right.replies, same]
    exact replies.symm
  · exact Alike.trans (fun p off => (ext p off).symm) (agree.trans right.outside)

#print axioms Report.compare

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
