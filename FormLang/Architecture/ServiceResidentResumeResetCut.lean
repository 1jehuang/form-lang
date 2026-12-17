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

theorem Jump.reset_at {ram dev x e a q out result steps}
    (g : Jump ram dev x e a q out result steps) (io : Repeat.Channels)
    (k : Nat) (le : k ≤ 4126) :
    ∃ p, Quiet k (returned io a.target.cpu out) p ∧ OnReset a out result io k p := by
  obtain ⟨s, left, _⟩ := g.reset.path.cut le
  have reached := left.drive
  obtain ⟨_, frame, access, halt, tail⟩ := g.reset.path.observe (.inl rfl) reached
  refine ⟨finish io a.target.cpu.m.mem s, ?_, s, rfl, reached, frame, access, halt,
    fun _ hi => g.reset.word reached hi, g.reset.cleared reached, tail, ?_⟩
  · intro origin ie u w irq
    exact drive_reset (io := io) (old := a.target.cpu.m.mem) reached
  · intro origin ie u w irq
    rw [g.restored]
    exact drive_reset (io := io) (old := a.target.cpu.m.mem) tail

#print axioms Jump.reset_at

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
