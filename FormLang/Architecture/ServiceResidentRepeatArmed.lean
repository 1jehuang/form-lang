import FormLang.Architecture.ServiceResidentRefill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {c : Call} {sel : XSt}

/-- Failure cleanup remains armed after intake and selection in the fixed 64-bit projection. -/
theorem armed (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    (pick : Scheduler.Pick (machine y) sel b.mask c) : Refusal.Armed origin sel := by
  have live := read.rows.transport pick.frame
  obtain ⟨_, _, _, _, _, saved, _, code, text⟩ := read.start.keep read.scan.front
  change Code (machine y).m.mem at code
  refine ⟨⟨ServiceResident.Abort.moved pick.frame saved,
    text.move (ServiceResidentWipe.Scrub.scheduled pick.frame),
    (Refusal.picked pick live.sp).trans ?_⟩, Code.frame code pick.frame, live.sp,
    Controller.source_ready live.ready.source⟩
  obtain ⟨core, ax, dx, z, f, sp, rfl, _⟩ := read.scan.link
  rfl

#print axioms armed
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
