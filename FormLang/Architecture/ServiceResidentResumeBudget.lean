import FormLang.Architecture.ServiceResidentResumeView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

/-- Guest and service charges in the fixed resident projection, with erasure at return. -/
theorem Jump.usage {ram dev x e a q out result steps}
    (g : Jump ram dev x e a q out result steps) :
    q.code.length ≤ 256 ∧ steps + 3 ≤ 95*q.code.length + 78 ∧
    a.service ≤ 100*q.code.length + 4217 ∧ ServicePilotRecurring.Cleared a.result ∧
    (∀ addr, 0x11b900 ≤ addr → addr < 0x11c100 → Scrub.Low.byte a.result addr = 0) ∧
    a.result.r 8 = 0 := by
  obtain ⟨u,z,inv⟩ := g.ran
  have bound := inv.cost.1
  refine ⟨g.call.paid.small, bound, ?_, g.call.clean⟩
  rw [g.price]
  unfold ServiceResidentStage.cost ServiceResidentStage.copyCost
  split <;> omega

#print axioms Jump.usage

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
