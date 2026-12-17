import FormLang.Architecture.ServiceResidentRenewReader

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

/-- Mask scratch writes preserve the fixed resident projection regardless of status. -/
theorem keep {ram e fs bank v} {s t : S}
    (clean : Controller.Sanitized ram e fs (machine s)) (held : Admission.Holds bank (machine s))
    (ext : Advance.keeps v (machine s)) (mem : Mask.Keeps s.base t.base) :
    Controller.Sanitized ram e fs (machine t) ∧ Admission.Holds bank (machine t) ∧
    Advance.keeps v (machine t) := by
  have same (p : Nat) (h : Mask.Away p) : (machine t).m.mem p = (machine s).m.mem p := mem p h
  refine ⟨⟨?_, clean.fresh.transport (fun p h => same p (by unfold Mask.Away; omega)),
    clean.pending.transport (fun p lo _ => same p (by unfold Mask.Away; omega)), ?_⟩,
    held.transport (fun p lo _ => same p (by unfold Mask.Away; omega)), ?_⟩
  · intro p lo hi
    rw [← clean.stage p lo hi, Scrub.Low.byte, Scrub.Low.byte, same _ (by unfold Mask.Away cell; omega)]
  · intro j hj
    rw [← clean.slot j hj, Scrub.Low.byte, Scrub.Low.byte,
      same _ (by unfold Mask.Away cell Admission.start; omega)]
  · intro p out priv gp
    refine (same p ?_).trans (ext p out priv gp)
    unfold Echo.Scratch at out
    unfold Scheduler.Private at priv
    unfold Mask.Away
    omega

#print axioms keep
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
