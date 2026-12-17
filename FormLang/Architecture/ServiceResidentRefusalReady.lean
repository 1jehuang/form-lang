import FormLang.Architecture.ServiceResidentEcho

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem mapped {ram f nonce n s t fs x e y w b j}
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    ServiceResidentPages.Ready resident (bytes (Controller.complete b e.frame.owner)) := by
  have live : ServiceResidentStage.Ready (Controller.publish b e.frame.owner) := by
    have sp : (Controller.publish b e.frame.owner).r RSP = b.r RSP :=
      (congrFun (Publish.regs _) RSP).trans (a.clearSlot.keep.regs RSP)
    refine a.post.reenter.transport sp ?_
    intro p low
    exact (a.output.frame p (by omega)).trans (a.clearSlot.keep.frame p (by omega))
  have same (z : XSt) : bytes (Scheduler.advance z) = bytes z := rfl
  rw [Controller.complete, same]
  exact Controller.source_ready live.source

#print axioms mapped
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
