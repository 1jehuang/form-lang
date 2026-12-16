import FormLang.Architecture.ServiceResidentNonceMapped
import FormLang.Architecture.ServiceResidentNonceText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServiceResidentWipe

/-- Every packed nonce prefix preserves the live ring and the return and scrub state. -/
theorem saved {ram cpu plan x p} {bs : List UInt8}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p) (le : bs.length ≤ 8) :
    let w := ServiceResidentPacked.write (Prime.arrive x p) 0x11b408 bs
    Scheduler.Table w (Sys.Kernel.rec 15) 0 ∧ w.m.mem 0x11b018 = 0x1003da ∧
    ServiceResidentPages.Ready resident (Prime.image w.m.mem) ∧
    ServiceResidentWipe.Scrub.Text (Prime.image w.m.mem) := by
  intro w
  have same (a : Nat) (ne : a ≠ 0x11b408) : w.m.mem a = p.mem a :=
    outside (Prime.arrive x p) le a ne
  obtain ⟨u, cut⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq : u = p := Option.some.inj (cut.taken.symm.trans set.actual)
  subst u
  refine ⟨set.ring.transport ?_, (same _ (by decide)).trans set.boundary.2.2.2,
    ready_frame cut.ready ?_, Scrub.Text.move (ServiceResident.Cleanup.initial boot) ?_⟩
  · intro a gp
    exact same a (by unfold Scheduler.GP at gp; omega)
  · intro a off
    unfold Written Scanned at off
    unfold Prime.image
    rw [same _ (by omega)]
  · intro a site
    unfold Scrub.Site at site
    exact (same a (by omega)).trans (cut.frame a (by unfold Prime.Allowed Scheduler.GP; omega))

#print axioms saved
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
