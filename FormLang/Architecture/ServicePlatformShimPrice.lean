import FormLang.Backend.X64GuestLow

namespace FormLang.Architecture.ServicePlatformShimPrice
open Backend.X64 Guest PairedService

/-- Exact retired instructions for any paired guest body, excluding RET. -/
theorem body {b tenant q x y n} (h : Input b tenant q) (e : Guest.Low.Entry b tenant q x)
    (path : XSteps guestProgram 0 x Guest.Low.stop y n) :
    n = 7 + Guest.meter q.input.toNat q.code := by
  obtain ⟨z,steps,_⟩ := (Low.every_return h e path).compare
  let p := project b tenant x
  let E := {wEnv 0 p with sp := p.r RSP, m0 := p.m.mem}
  have a := start_ok h x 0
  have high : Rel E (source b tenant x) (Low.shifted b tenant x) := by
    refine ⟨by simp [Low.shifted,E,wEnv],by simp [Low.shifted,E,p,RSP,GP],?_,
      a.words,a.mem,a.fits,fun _ _ => rfl,a.supervisor⟩
    intro r u hu
    simp [Low.shifted,(homeO_ne hu).2.2.2.2,a.regs r u hu]
  obtain ⟨_,_,_,_,run,_⟩ := guest_refines a.load (by simpa [Win,E,p] using a.span) high steps
  exact meter_srun a.load run

end FormLang.Architecture.ServicePlatformShimPrice
