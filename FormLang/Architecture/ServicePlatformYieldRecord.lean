import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldRecord
open Backend.X64ShippedAccept BootByteWalk

/-- The first job's root and peer pointer, and the peer's self pointer. -/
theorem record {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
    (keep : ∀ a, (0x109000 ≤ a ∧ a < 0x10cf08) ∨ (0x113000 ≤ a ∧ a < 0x117000) → m a = ram a) :
    word m 0x109008 = 0x103000 ∧ word m 0x109010 = 0x113000 ∧ word m 0x113000 = 0x113000 := by
  have read (a : Nat) (r : (0x109000 ≤ a ∧ a+8 ≤ 0x10cf08) ∨
      (0x113000 ≤ a ∧ a+8 ≤ 0x117000)) :
      word m a = Sys.KBootPages.le staged (8192+(a-0x101000)) 8 := by
    have eq := ServiceLoader.cold staged_receipt ram a (by omega) (by omega)
    rw [ServicePlatform.reload h] at eq
    have interval (v n : Nat) (lo : a ≤ v) (hi : v+n ≤ a+8) :
        readLE m v n = readLE ram v n := by
      induction n generalizing v with
      | zero => rfl
      | succ n ih => rw [readLE, readLE, keep v (by omega), ih (v+1) (by omega) (by omega)]
    exact (interval a 8 (Nat.le_refl _) (Nat.le_refl _)).trans eq
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [read _ (by decide), stagedView.le]; decide +kernel

#print axioms record
end FormLang.Architecture.ServicePlatformYieldRecord
