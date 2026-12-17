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

theorem funded {ram f nonce n s t u e y w b j last cs} {es : List Entry} {z xs ops a k}
    (d : Issue.Settled ram f nonce n s t (es.map Entry.frame) u e y w b j)
    (rest : Issue.Sweep ram f nonce last (Controller.complete b e.frame.owner) cs es z xs ops a k) :
    Funding u e es := by
  cases rest with
  | idle => trivial
  | hit _ pick _ _ _ next _ =>
    obtain ⟨_, _, delivery⟩ := next.projected
    refine ⟨_, _, ?_, next.post.ledger, delivery.balance⟩
    have published : Admission.Holds t (Controller.complete b e.frame.owner) := by
      apply d.output.bank.transport
      intro a _ _
      rfl
    have moved := published.transport (fun a lo hi =>
      pick.frame.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega))
    intro i hi
    exact (d.post.paidBefore i hi).trans ((moved i hi).symm.trans (delivery.before.held i hi))

#print axioms funded

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
