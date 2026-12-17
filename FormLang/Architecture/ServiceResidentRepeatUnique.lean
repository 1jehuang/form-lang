import FormLang.Architecture.ServiceResidentRepeatPartial
import FormLang.Architecture.ServiceResidentRepeatNative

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

/-- Any terminal run from the translated post-CALL state has the selected gate and exact length. -/
theorem selected (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    {sel c} (pick : Scheduler.Pick (machine y) sel b.mask c)
    {n t} (run : Advance.run n (.native 0 (Submit.translated (machine y) (machine v))) = some t)
    (stop : Advance.Terminal t) : n = 40+16*c.probes ∧ t = .gate ⟨0x11e5ad,sel⟩ := by
  have gate : Advance.Terminal (.gate ⟨0x11e5ad,sel⟩) := Or.inr rfl
  exact Advance.unique run stop (Repeat.native read pick).2.path gate

#print axioms selected

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
