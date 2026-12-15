import FormLang.Architecture.ServicePlatformExitFrame
import FormLang.Architecture.ServicePlatformFinalSafe

namespace FormLang.Architecture.ServicePlatformFinalFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte readback)

variable {irq u y z : XSt} {m : Bytes} (mem : irq.m.mem = word m)
    (rd : BootExitToReset.Ready true irq u) (eff : Scrub.Low.Result .b u y)
    (outside : ∀ j, (j < 0x116f18 ∨ 0x116f50 ≤ j) → j ≠ 0x113000 → j ≠ 0x101130 →
      (output z).m.mem j = y.m.mem j)
include mem rd eff outside

theorem off (j : Nat) (body : j < 0x111000 ∨ 0x113008 ≤ j)
    (stack : j < 0x116f08 ∨ 0x117000 ≤ j) (result : j < 0x101130 ∨ 0x101138 ≤ j) :
    byte (output z) j = m j := by
  apply readback
  refine (outside _ (by omega) (by omega) (by omega)).trans ?_
  refine (eff.frame _ ?_ ?_).trans ((rd.rest _ ?_).trans (congrFun mem _))
  · change j - j % 8 < 0x116f08 ∨ 0x116f38 ≤ j - j % 8
    omega
  · intro i hi
    rw [show Scrub.Low.first .b = 0x111000 / 8 by decide]
    omega
  · have low : 0x116f08 ≤ BootSerialAccess.word true 2 := by decide
    have high : BootInterrupt.frame true + 120 ≤ 0x117000 := by decide
    unfold BootExitToReset.Outside
    omega

theorem tables (h : ServicePlatformUserTables.Tables m) :
    ServicePlatformUserTables.Tables (byte (output z)) := by
  intro tenant l hl i hi
  have same : word (byte (output z)) ((Sys.KBootPages.root tenant + l)*4096 + 8*i) =
      word m ((Sys.KBootPages.root tenant + l)*4096 + 8*i) := by
    apply ServicePlatformYieldState.agree
    intro j lo high
    have range : Sys.KBootPages.root tenant = 259 ∨ Sys.KBootPages.root tenant = 269 := by
      cases tenant <;> decide
    exact off mem rd eff outside j (by omega) (by omega) (by omega)
  rw [same]
  exact h tenant l hl i hi

#print axioms off
#print axioms tables
end FormLang.Architecture.ServicePlatformFinalFrame
