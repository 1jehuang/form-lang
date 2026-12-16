import FormLang.Architecture.ServiceResidentDoneEnd
import FormLang.Architecture.ServiceResidentDoneFailure

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentWipe

theorem Flow.whole {ram x h s n t st d f} (p : Flow st d f n s t)
    (a : Enroll.Started ram x st d h s) (ie : Bool) :
    launch x ie st d f (Enroll.price s.reads h + n) = some (hand ie t) :=
  link (opening a ie f).1 (active_run p.run)

theorem End.whole {ram x h s n t st d f ok} (e : End x st d f s n t ok)
    (a : Enroll.Started ram x st d h s) (ie : Bool) :
    launch x ie st d f (Enroll.price s.reads h + (n + Scrub.cost ok)) =
      some (.scrub t (last t ok)) ∧ Terminal (.scrub t (last t ok)) := by
  refine ⟨link (opening a ie f).1 (e.terminal ie), ?_⟩
  change (last t ok).out ≠ none
  rw [e.out]
  exact Option.some_ne_none _

#print axioms Flow.whole
#print axioms End.whole

end FormLang.Architecture.ServiceResidentWitnessElf.Done
