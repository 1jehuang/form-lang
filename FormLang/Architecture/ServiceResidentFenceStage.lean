import FormLang.Architecture.ServiceResidentFenceWork

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {x : XSt} {e : Entry} {a : Report}

/-- Every staging prefix preserves RAM outside the resident region. -/
theorem stage_at {dev req endAt result steps}
    (g : Resume.Jump ram dev x e a req endAt result steps) (k : Nat)
    (le : k ≤ ServiceResidentStage.cost req.code.length) :
    ∃ u, Transfer.run k (Transfer.entry a.charged) = some u ∧ Outside a.charged u.cpu := by
  obtain ⟨_, _, u, _, cut, _⟩ := g.stage_at ⟨0, 0, []⟩ k le
  refine ⟨u, cut.reached, ?_⟩
  intro p off
  apply cut.memory
  unfold reserved at off
  unfold Transfer.Write
  rintro (rfl | rfl | rfl | rfl | ⟨i, _, hi, rfl⟩) <;> omega

#print axioms stage_at

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
