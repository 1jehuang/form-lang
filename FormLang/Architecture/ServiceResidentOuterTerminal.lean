import FormLang.Architecture.ServiceResidentOuterTrace
import FormLang.Architecture.ServiceResidentBus

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)
open ServiceResidentBus

/-- Any executed cleanup prefix, including a failed scan, extends the exterior trace. -/
theorem Trace.terminal {ram p w rs pc c k ie f q u m us} (a : Trace ram p (bytes w) rs)
    (cert : ServiceResidentBus.Certified w pc c k) (run : executeAt w pc ie f q = some (u,m,us)) :
    Frame w k q u m us ∧ Trace ram (p ++ events q) m (rs ++ us) := by
  have frame := cert.everyCut run
  exact ⟨frame, a.join ⟨frame.separated.outside, frame.separated.replies⟩⟩

/-- At the certified tick count, faithful reads yield cleared memory in the resident projection. -/
theorem Trace.complete {ram p w rs pc c k} (a : Trace ram p (bytes w) rs)
    (cert : ServiceResidentBus.Certified w pc c k) (ie : Bool) (q : List Pulse) (done : ticks q = k) :
    ∃ m us, executeAt w pc ie faithful q = some (ServiceResidentWipe.Scrub.final resident w.r c,m,us) ∧
      ServiceResidentWipe.Cleared m ∧ Trace ram (p ++ events q) m (rs ++ us) := by
  have run := (cert.liveOut ie q).2 done
  obtain ⟨frame, trace⟩ := a.terminal cert run
  exact ⟨_, _, run, (frame.late (by rw [done]; exact Nat.sub_le _ _)).2, trace⟩

#print axioms Trace.terminal
#print axioms Trace.complete

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
