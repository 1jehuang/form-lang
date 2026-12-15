import FormLang.Architecture.ServicePlatformUserTables

namespace FormLang.Architecture.ServicePlatformShimMark
open BootByteWalk hiding dirty
open Sys.KBootPages ServicePlatformUserTables

private theorem outside (bit : Nat → Nat) (m : Bytes) (a b n : Nat) (h : a < b ∨ b+n ≤ a) :
    readLE (mark bit m a) b n = readLE m b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih _ (by omega)]
    simp [mark, show b ≠ a by omega]

private theorem dirty_here (m : Bytes) (a : Nat) :
    word (BootByteWalk.dirty m a) a = X86.setD (word m a) := by
  unfold word BootByteWalk.dirty
  rw [readLE, readLE.eq_2 m a 7, outside _ _ _ _ _ (by omega)]
  simp only [mark, ite_true, UInt8.toNat_ofNat', X86.setD, X86.dBit, decide_eq_true_eq]
  have := (m a).toNat_lt
  split <;> split <;> omega

theorem dirty {m : Bytes} (h : Tables m) (a : Nat) (aligned : a%8 = 0) :
    Tables (BootByteWalk.dirty m a) := by
  intro t l hl i hi
  apply X86.Ni.Same.trans _ (h t l hl i hi)
  by_cases eq : (root t + l)*4096 + 8*i = a
  · rw [eq, dirty_here]
    exact X86.Ni.same_setD _
  · unfold word BootByteWalk.dirty
    rw [outside _ _ _ _ _ (by omega)]
    exact X86.Ni.Same.refl _

theorem written {m : Bytes} (h : Tables m) (t : Tenant) (ra : Nat) :
    Tables (ServicePlatformFirstWrites.put (BootByteWalk.dirty m (root t*4096+12288+8*4))
      ((root t + 5)*4096 + 4088) ra) := by
  exact (dirty h _ (by omega)).write _ ra (by cases t <;> decide)

end FormLang.Architecture.ServicePlatformShimMark
