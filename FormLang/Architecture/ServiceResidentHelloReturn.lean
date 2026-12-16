import FormLang.Architecture.ServiceResidentHelloDefs
import FormLang.Architecture.ServiceResidentPrime
import FormLang.Architecture.ServiceResidentBus

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open Backend.X64 ServiceResidentWipe

/-- Restore the projected greeting registers over the initialized RAM. -/
def returned (x : XSt) (u : Prime.S) (s : S) : XSt :=
  let reg := fun q => match q with
    | 0 => s.ax
    | 1 => s.cx
    | 2 => s.dx
    | 4 => s.sp
    | 7 => s.di
    | _ => x.r q % W64
  {x with m := {x.m with mem := u.mem, reg := reg}, zf := s.zf}

theorem shutdown {ram cpu plan x u} {s : S} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x u) (sp : s.sp = 0x11b020) (ax : s.ax = 0) :
    ServiceResident.Callee x (returned x u s) ∧
    ServiceResidentBus.Certified (returned x u s) 0x1003da false 20523 := by
  obtain ⟨v, cut⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq : v = u := Option.some.inj (cut.taken.symm.trans set.actual)
  subst v
  refine ⟨⟨sp, rfl, rfl, rfl, rfl, rfl, rfl⟩, ServiceResidentBus.certify ?_⟩
  refine ⟨Scrub.ret_link (w := returned x u s) (clean := false) ?_ ax, cut.ready⟩
  apply Scrub.Text.move (ServiceResident.Cleanup.initial boot)
  intro a site
  apply cut.frame
  unfold Scrub.Site at site
  unfold Prime.Allowed Scheduler.GP
  omega

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
