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
variable {ram : BootByteWalk.Bytes} {x : XSt} {nonce n : Nat}
variable {f : Controller.Inputs} {e : Entry} {a : Report}

theorem answer_at (job : Work ram f nonce n x e a) (k : Nat) (le : k ≤ Resume.writing e) :
    ∃ u, Answer.run k (Answer.entry e.response a.result) = some u ∧ Outside x u.cpu := by
  unfold Resume.writing at le
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst k
    exact ⟨_, job.publish.path.run, (work job).pub⟩
  obtain ⟨u, run⟩ := Option.ne_none_iff_exists'.mp ((job.publish.first k).1.mpr le)
  refine ⟨u, run, (work job).result.trans ?_⟩
  intro p off
  unfold reserved at off
  exact Answer.held (y := u.cpu) (job.publish.prefix_memory run (by omega))
    (by omega) job.publish.initial.small p (by omega)

#print axioms answer_at

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
