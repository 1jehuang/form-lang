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

theorem Jump.stage_at {ram dev x e a q out result steps}
    (g : Jump ram dev x e a q out result steps) (io : Repeat.Channels) (k : Nat)
    (le : k ≤ ServiceResidentStage.cost q.code.length) :
    ∃ p, Quiet k (.stage io (Transfer.entry a.charged)) p ∧ OnStage e a q io k p := by
  have path := (g.call.path.replay g.call.text).2
  have split := Transfer.first path (Or.inl rfl) k
  obtain ⟨s, before⟩ := Option.ne_none_iff_exists'.mp (split.1.mpr le)
  have after := split.2.2 s before
  rw [← g.entry] at after
  exact ⟨.stage io s, fun _ _ _ _ _ => stage before, s, rfl, g.call.cut before,
    fun _ _ _ _ _ => stage after⟩

#print axioms Jump.stage_at

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
