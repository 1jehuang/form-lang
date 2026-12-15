import FormLang.Architecture.ServicePlatformRouteStep

namespace FormLang.Architecture.ServicePlatformRouteBounds
open Backend.X64 ServicePlatformRouteStep

theorem bounds {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m) (y : XSt)
    (ok : y.m.mem (y.r 6) % 2^64 = 1) (val : y.m.mem (y.r 6 + 8) % 2^64 ≤ 255) :
    Path m ⟨y,0x1003a3,0,[]⟩ ⟨{y with cf := false, zf := false},0x1003cc,0,[]⟩ 6 := by
  obtain ⟨_, _, _, _, _, a, b, c, d, e, f, _⟩ := ServicePlatformRouteDecode.sites txt
  unfold XSt.r at ok
  have noJump : (!decide (y.m.mem (y.r 6 + 8) % 2^64 < 255) &&
      !decide (y.m.mem (y.r 6 + 8) % 2^64 = 255)) = false := by
    rcases Nat.lt_or_eq_of_le val with lt | eq
    · simp [lt]
    · simp [eq]
  refine .step a (.step b ?_)
  simp [act, XSt.r, ok]
  refine .step c (.step d ?_)
  unfold XSt.r at noJump
  simp only [act, XSt.r]
  erw [noJump]
  refine .step e (.step f ?_)
  simp [act, XSt.r, ok]
  exact .refl _

#print axioms bounds
end FormLang.Architecture.ServicePlatformRouteBounds
