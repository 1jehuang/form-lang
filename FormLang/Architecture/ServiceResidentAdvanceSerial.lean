import FormLang.Architecture.ServiceResidentAdvancePlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem serial {ram f nonce n s t u e y w b j last cs} {es : List Entry} {z xs ops a k}
    (d : Issue.Settled ram f nonce n s t (es.map Entry.frame) u e y w b j)
    (rest : Issue.Sweep ram f nonce last (Controller.complete b e.frame.owner) cs es z xs ops a k) :
    Serial e es := by
  cases rest with
  | idle => trivial
  | hit _ pick _ _ _ next _ =>
    obtain ⟨_, _, delivery⟩ := next.projected
    have kept := pick.frame.keep 0x11b400 (by unfold Scheduler.GP; decide)
      (by unfold Scheduler.Private; decide)
    have published : (Controller.complete b e.frame.owner).m.mem 0x11b400 = e.number :=
      d.output.number
    exact ⟨delivery.number.trans (congrArg Nat.succ
      (delivery.before.seq.symm.trans (kept.trans published))), delivery.limit⟩

#print axioms serial

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
