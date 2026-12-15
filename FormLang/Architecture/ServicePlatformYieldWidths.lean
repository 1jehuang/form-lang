import FormLang.Architecture.ServicePlatformYieldCall
import FormLang.Architecture.ServicePlatformYieldSpill

namespace FormLang.Architecture.ServicePlatformYieldWidths
open ServicePlatformYieldSpill (regs)

/-- The call replaces RBX with the job address and preserves the other five
spill sources from the interrupt frame. -/
theorem fits {o e c} (h : ServicePlatformYieldState.State o e)
    (a : ServicePlatformYieldCall.Called o e c) (i : Nat) (hi : i < regs.length) :
    c.args.r regs[i] < 2^64 := by
  rw [a.projected]
  change i < 6 at hi
  match i with
  | 0 => exact (by decide : 0x109000 < 2^64)
  | 1 => exact h.input.fits 5 (by decide)
  | 2 => exact h.input.fits 12 (by decide)
  | 3 => exact h.input.fits 13 (by decide)
  | 4 => exact h.input.fits 14 (by decide)
  | 5 => exact h.input.fits 15 (by decide)
  | _+6 => omega

end FormLang.Architecture.ServicePlatformYieldWidths
