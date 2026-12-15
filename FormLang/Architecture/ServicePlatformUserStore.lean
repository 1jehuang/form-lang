import FormLang.Architecture.ServicePlatformUserTables
import FormLang.Architecture.ServicePlatformStepMarks

namespace FormLang.Architecture.ServicePlatformUserStore
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserTables
open ServicePlatformInitInput ServicePlatformInitABI ServicePlatformInitBytes

variable {ram m : Bytes} {x y : XSt}

/-- The overlay keeps all eight live bytes of every aligned table entry. -/
private theorem retained (f : Frame (input ram) x) (g : Frame (input ram) y)
    (m : Bytes) (a : Nat) (keep : Keep a) (aligned : a % 8 = 0) :
    word (ServicePlatformStepMemory.store x y m) a = word m a := by
  have interval (i n : Nat) (bound : i + n ≤ 8) :
      readLE (ServicePlatformStepMemory.store x y m) (a+i) n = readLE m (a+i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have same : ServicePlatformStepMemory.store x y m (a+i) = m (a+i) := by
        unfold ServicePlatformStepMemory.store
        apply ite_eq_left
        have base : a+i - (a+i) % 8 = a := by omega
        rw [byte, byte, base, f a keep, g a keep]
      rw [readLE, readLE, same, Nat.add_assoc a i 1, ih (i+1) (by omega)]
  simpa only [Nat.add_zero, word] using interval 0 8 (by decide)

theorem store (f : Frame (input ram) x) (g : Frame (input ram) y) (h : Tables m) :
    Tables (ServicePlatformStepMemory.store x y m) := by
  intro t l hl i hi
  have keep : Keep ((root t + l) * 4096 + 8*i) := by
    unfold Keep
    cases t <;> simp only [root] <;> omega
  rw [retained f g m _ keep (by omega)]
  exact h t l hl i hi

theorem step (f : Frame (input ram) x) (g : Frame (input ram) y) (h : Tables m) (t : Tenant) :
    Tables (ServicePlatformStepMemory.store x y (ServicePlatformStepRead.afterReads t m 15)) := by
  rw [ServicePlatformStepMarks.repeated t m 14]
  exact store f g (h.post t)

end FormLang.Architecture.ServicePlatformUserStore
