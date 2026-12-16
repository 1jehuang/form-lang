import FormLang.Architecture.ServiceResidentSubmitFrame
import FormLang.Architecture.ServiceResidentEnrollDrain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- Every projected intake prefix preserves the caller's saves, clean staging and scrub text. -/
theorem «protected» {ram x h s st d n u} (a : Enroll.Prepared ram x h s)
    (tr : Trail st d n s u) :
    Prologue.Saved x (machine u) ∧ Controller.CleanStage (machine u) ∧
    ServiceResidentWipe.Scrub.Text (ServicePilotLiveDecode.bytes (machine u)) := by
  have keep (p : Nat) (hp : Away p) : (machine u).m.mem p = (machine s).m.mem p :=
    tr.keep p hp
  refine ⟨a.saved.transport ?_, ?_, a.safe.1.move ?_⟩
  · intro p lo hi
    exact keep p (by unfold Away; omega)
  · intro p lo hi
    rw [← a.safe.2 p lo hi, Scrub.Low.byte, Scrub.Low.byte, keep _ (by unfold Away cell; omega)]
  · intro p hp
    unfold ServiceResidentWipe.Scrub.Site at hp
    exact keep p (by unfold Away; omega)

#print axioms «protected»

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
