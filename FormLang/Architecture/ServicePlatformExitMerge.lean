import FormLang.Architecture.ServicePlatformExitLive
import FormLang.Architecture.ServicePlatformIntMerge

namespace FormLang.Architecture.ServicePlatformExitMerge
open ServicePlatformExitLive (Live)
open ServicePlatformExitRun (event eventAt user flags)
open ServicePlatformIntFrame (exited stub hardware exit_off_at)

theorem exterior_at (i : Bool) {ram u s m} (a : Live ram u s m i) (gf : Nat → Nat) (j : Nat)
    (h : ¬ ServicePlatform.reserved j) : (eventAt i u s m gf).ram j = m j := by
  apply exit_off_at i m (u := user u s 0x200044) a.top
  unfold ServicePlatform.reserved at h
  cases i
  · change j < 0x10cfc8 ∨ 0x10d000 ≤ j; omega
  · change j < 0x116fc8 ∨ 0x117000 ≤ j; omega

/-- The live selectors and stack fix the frame apart from the projected flags. -/
theorem merge_at (i : Bool) {ram u v s t m n dev} (a : Live ram u s m i) (b : Live ram v t n i)
    (f : flags s = flags t) (same : m = ServicePlatformDma.merge n dev) (gf : Nat → Nat) :
    (eventAt i u s m gf).ram = ServicePlatformDma.merge (eventAt i v t n gf).ram dev := by
  funext j
  by_cases h : ServicePlatform.reserved j
  · rw [ServicePlatformDma.inside _ _ _ h]
    simp only [eventAt, exited, stub, hardware, user, a.top, b.top, a.cs, b.cs, a.ss, b.ss,
      a.stack, b.stack, f, ServicePlatformFirstWrites.put, same, ServicePlatformDma.inside _ _ _ h]
  · rw [exterior_at i a gf j h, same, ServicePlatformDma.outside _ _ _ h,
      ServicePlatformDma.outside _ _ _ h]

theorem exterior {ram u s m} (a : Live ram u s m) (gf : Nat → Nat) (j : Nat)
    (h : ¬ ServicePlatform.reserved j) : (event u s m gf).ram j = m j := by
  exact exterior_at false a gf j h

theorem merge {ram u v s t m n dev} (a : Live ram u s m) (b : Live ram v t n)
    (f : flags s = flags t) (same : m = ServicePlatformDma.merge n dev) (gf : Nat → Nat) :
    (event u s m gf).ram = ServicePlatformDma.merge (event v t n gf).ram dev := by
  exact merge_at false a b f same gf

#print axioms exterior_at
#print axioms merge_at
#print axioms exterior
#print axioms merge
end FormLang.Architecture.ServicePlatformExitMerge
