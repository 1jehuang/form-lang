import FormLang.Architecture.ServicePlatformInstallMemory

namespace FormLang.Architecture.ServicePlatformInstallFrame
open ServicePlatformInstallMemory ServicePlatformInstallStore BootByteWalk

def target (m : Bytes) (v : Nat) :=
  if v < 32 then readLE m (0x100d14+4*v) 4 else if v = 32 then 0x100223
  else if v = 128 then 0x100229 else 0x100232

def attr (v : Nat) := if v ≤ 32 then 0x8e00 else 0xee00

private theorem overwrite (s m : Bytes) (p ax dx ret i : Nat) (small : i < 8) :
    save s p ax dx ret (p+i) = gate m p ax dx (p+i) := by
  simp only [save, gate, store]
  repeat' first | rfl | split
  omega

private theorem entry (m : Bytes) (v i n : Nat) (lt : v < 32) (hv : v < n) (small : i < 8) :
    let p := 0x102000+16*v
    entries m n (p+i) = gate m p (readLE m (0x100d14+4*v) 4) 0x8e00 (p+i) := by
  dsimp only
  induction n with
  | zero => omega
  | succ n ih =>
    rw [entries]
    by_cases h : v = n
    · subst n
      exact overwrite _ _ _ _ _ _ _ small
    · rw [ServicePlatformInstallMemory.off _ _ _ _ _ _ (by omega) (by omega), ih (by omega)]

theorem exact (m : Bytes) (v i : Nat) (vec : v ≤ 32 ∨ v = 128 ∨ v = 129) (small : i < 8) :
    let p := 0x102000+16*v
    installed m (p+i) = gate m p (target m v) (attr v) (p+i) := by
  dsimp only
  rw [installed]
  by_cases h : v = 129
  · subst v
    exact overwrite _ _ 0x102810 _ _ _ i small
  rw [ServicePlatformInstallMemory.off _ _ _ _ _ _ (by omega) (by omega), first]
  by_cases k : v = 128
  · subst v
    exact overwrite _ _ 0x102800 _ _ _ i small
  rw [ServicePlatformInstallMemory.off _ _ _ _ _ _ (by omega) (by omega), timer]
  by_cases t : v = 32
  · subst v
    exact overwrite _ _ 0x102200 _ _ _ i small
  have lt : v < 32 := by omega
  rw [ServicePlatformInstallMemory.off _ _ _ _ _ _ (by omega) (by omega), target,
    ite_eq_left lt, attr, ite_eq_left (Nat.le_of_lt lt)]
  exact entry m v i 32 lt lt small

theorem other (m : Bytes) (a : Nat) (sp : a < 0x10cf48 ∨ 0x10cf50 ≤ a)
    (out : ∀ v, v ≤ 32 ∨ v = 128 ∨ v = 129 → a < 0x102000+16*v ∨ 0x102000+16*v+8 ≤ a) :
    installed m a = m a := by
  rw [installed, ServicePlatformInstallMemory.off _ _ _ _ _ a sp (out 129 (by decide)),
    first, ServicePlatformInstallMemory.off _ _ _ _ _ a sp (out 128 (by decide)),
    timer, ServicePlatformInstallMemory.off _ _ _ _ _ a sp (out 32 (by decide))]
  suffices ∀ n, n ≤ 32 → entries m n a = m a from this 32 (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [entries, ServicePlatformInstallMemory.off _ _ _ _ _ a sp (out n (by omega)), ih (by omega)]

#print axioms exact
#print axioms other
end FormLang.Architecture.ServicePlatformInstallFrame
