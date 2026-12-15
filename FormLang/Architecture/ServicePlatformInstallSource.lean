import FormLang.Architecture.ServicePlatformIntDescriptor

namespace FormLang.Architecture.ServicePlatformInstallSource
open ServicePlatformSnapshot BootByteWalk

theorem little (ram pad : Bytes) (a n : Nat) (lo : 0x1000 ≤ a) (hi : a+n ≤ 0x1db4) :
    readLE ram (0xff000+a) n = Sys.KBootPages.le (image ram pad) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readLE, Sys.KBootPages.le, ServicePlatformSnapshot.read ram pad a (.inl ⟨lo, by omega⟩),
      physical, ite_eq_left (show a < 0x19000 by omega), Nat.add_assoc,
      ih (a+1) (by omega) (by omega)]

theorem source (ram : Bytes) (j : Nat) (lt : j < 32) :
    readLE ram (0x100d14+4*j) 4 = Sys.KBootPages.le (image ram ram) (0x1d14+4*j) 4 := by
  rw [← little ram ram (0x1d14+4*j) 4 (by omega) (by omega), ← Nat.add_assoc]

theorem word32 (ram : Bytes) (a : Nat) : readLE ram a 4 < 2^32 := by
  simp only [readLE]
  have := (ram a).toNat_lt
  have := (ram (a+1)).toNat_lt
  have := (ram (a+1+1)).toNat_lt
  have := (ram (a+1+1+1)).toNat_lt
  omega

end FormLang.Architecture.ServicePlatformInstallSource
