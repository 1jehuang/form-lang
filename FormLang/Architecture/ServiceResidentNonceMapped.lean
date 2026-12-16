import FormLang.Architecture.ServiceResidentNonceChain
import FormLang.Architecture.ServiceResidentNonceFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServiceResidentWipe

/-- The packed nonce prefix changes neither scrub text nor the boot page tables. -/
theorem shutdown {ram cpu plan x p} {v : S} {bs : List UInt8}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p) (le : bs.length ≤ 8)
    (mem : v.base = ServiceResidentPacked.write (Prime.arrive x p) 0x11b408 bs)
    (sp : v.sp = 0x11b020) (ax : v.ax = 0) :
    ServiceResident.Callee x (returned x p v) ∧
    ServiceResidentBus.Certified (returned x p v) 0x1003da false 20523 := by
  obtain ⟨u, cut⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq : u = p := Option.some.inj (cut.taken.symm.trans set.actual)
  subst u
  have same (a : Nat) (ne : a ≠ 0x11b408) : v.base.m.mem a = p.mem a := by
    rw [mem]
    exact outside (Prime.arrive x p) le a ne
  refine ⟨⟨sp, rfl, rfl, rfl, rfl, rfl, rfl⟩, ServiceResidentBus.certify ?_⟩
  refine ⟨Scrub.ret_link (w := returned x p v) (clean := false) ?_ ax, ?_⟩
  · apply Scrub.Text.move (ServiceResident.Cleanup.initial boot)
    intro a site
    unfold Scrub.Site at site
    exact (same a (by omega)).trans (cut.frame a (by unfold Prime.Allowed Scheduler.GP; omega))
  · apply ready_frame cut.ready
    intro a off
    unfold Written Scanned at off
    change Prime.image v.base.m.mem a = Prime.image p.mem a
    unfold Prime.image
    rw [same _ (by omega)]

#print axioms shutdown
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
