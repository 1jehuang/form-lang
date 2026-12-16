import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentNonceMapped

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

/-- Refusal preserves the caller and admits scrub with the partial bank intact. -/
theorem shutdown {ram cpu plan x p} {c : Core} {i ax cx dx : Nat} {z f : Bool}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p) (back : Back x p c)
    (ax0 : ax = 0) :
    let v := point {c with sp := 0x11b020} 0x1003da i ax cx dx z f
    ServiceResident.Callee x (machine v) ∧
    ServiceResidentBus.Certified (machine v) 0x1003da false 20523 := by
  intro v
  obtain ⟨u, cut⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq : u = p := Option.some.inj (cut.taken.symm.trans set.actual)
  subst u
  refine ⟨⟨rfl, back.rbx, back.bp, back.r12, back.r13, back.r14, back.r15⟩,
    ServiceResidentBus.certify ?_⟩
  refine ⟨Scrub.ret_link (w := machine v) (clean := false) ?_ ax0, ?_⟩
  · apply Scrub.Text.move (ServiceResident.Cleanup.initial boot)
    intro a site
    unfold Scrub.Site at site
    exact (back.mem a (by unfold Outside; omega)).trans
      (cut.frame a (by unfold Prime.Allowed Scheduler.GP; omega))
  · apply ready_frame cut.ready
    intro a off
    unfold Written Scanned at off
    change Prime.image c.base.m.mem a = Prime.image p.mem a
    unfold Prime.image
    rw [back.mem _ (by unfold Outside; omega)]

#print axioms shutdown
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
