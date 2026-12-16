import FormLang.Architecture.ServiceResidentScrubChain
import FormLang.Architecture.ServiceResidentBoundary

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Continue from the supplied resident state without restarting the controller. -/
theorem finished {ram f h s x bs rs es y ops a k}
    (p : Controller.Loop ram f h s x bs rs es y ops a k)
    (clean : Controller.CleanStage x)
    (txt : ServiceResidentWipe.Scrub.Text (ServicePilotLiveDecode.bytes x)) :
    Controller.CleanStage y ∧ ServiceResident.Cleanup.Chain ram f h.nonce es y := by
  induction p with
  | stop => exact ⟨clean, txt, by simp⟩
  | turn t _ ih =>
    have first := ServiceResident.Cleanup.sweep t.path.steps
      (txt.move (ServiceResidentWipe.Scrub.received t.valid t.cursor t.before.pending))
    obtain ⟨done, rest⟩ := ih (ServiceResident.clean_turn t clean) first.text
    exact ⟨done, rest.text, List.forall_mem_append.mpr ⟨first.issued, rest.issued⟩⟩

#print axioms finished
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
