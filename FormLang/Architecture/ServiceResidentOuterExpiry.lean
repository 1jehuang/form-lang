import FormLang.Architecture.ServiceResidentOuterDefs
import FormLang.Architecture.ServiceResidentScrubTimer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

theorem expiry {mem q c d a z k next o} {cl : Preemption.Template mem q c d a z k next o}
    {b g irr i j l stop} (ref : Preemption.Reference mem q c d a z k)
    (bad : Expired.Failure cl b g irr i j l stop) :
    Keeps c stop ∧ Keeps stop (ServicePilotRestoreRaw.raw stop c.m.mem) := by
  constructor
  · intro p off
    unfold reserved at off
    refine Eq.trans ?_ (congrArg (fun w : XSt => w.m.mem p) ref.fixed)
    by_cases low : p < 0x100000
    · exact ServiceResidentWipe.Scrub.expiration bad p (.inl (by omega))
    · exact bad.before p (by omega)
  · intro p off
    apply ServicePilotRestoreRaw.off
    unfold reserved at off
    unfold ServicePilotKeptMasked.Masked
    omega

theorem handoff {x i c q} (hi : i < 16)
    (hand : ServiceResidentStage.Handoff q (Admission.issue x i) c) : Keeps x c := by
  intro p off
  unfold reserved at off
  by_cases low : p < 0x100000
  · exact (hand.below p (by omega)).trans (Admission.frame x hi p (.inl (by omega)))
  · exact (hand.frame p (by omega) (.inr (by omega))).trans (Admission.frame x hi p (.inr (by omega)))

#print axioms expiry
#print axioms handoff

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
