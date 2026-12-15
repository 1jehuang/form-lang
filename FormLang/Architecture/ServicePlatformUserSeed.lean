import FormLang.Architecture.ServicePlatformStepStore
import FormLang.Architecture.ServicePlatformFirstWrites

namespace FormLang.Architecture.ServicePlatformUserSeed
open Backend.X64 BootByteWalk ServicePlatformInitBytes ServicePlatformInitInput ServicePlatformInitABI

def seed (ram : Bytes) := ServicePlatformFirstWrites.put ram 0x10cf48 0x10011b

def backing (ram m : Bytes) : Bytes := fun a =>
  if 0x103000 ≤ a ∧ a < 0x106000 ∧ 8 ≤ a % 4096 then ram a else m a

private theorem outside_word {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram)
    (p : Nat) (outside : p < 0x103000 ∨ 0x106000 ≤ p) (ne : p ≠ 0x10cf48) :
    (input ram).m.mem p = word ram p := by
  refine ((ServicePlatformInitWarm.ready h).frame p outside).trans ?_
  have call : (ServicePlatformCall.after ram).m.mem p =
      if p = 0x10cf48 then 0x10011b else word ram p :=
    congrFun (ServicePlatformCall.issued h).mem p
  exact call.trans (ite_eq_right ne)

theorem seed_eq {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    seed ram = backing ram (byte (input ram)) := by
  funext a
  unfold backing
  split
  · exact ServicePlatformFirstWrites.off _ _ _ _ (by omega)
  · by_cases retAddr : a - a % 8 = 0x10cf48
    · symm
      apply readback
      rw [retAddr, ret h, seed, ServicePlatformFirstWrites.readback]
    rw [seed, ServicePlatformFirstWrites.off _ _ _ _ (by omega)]
    symm
    refine readback ram (input ram) a ?_
    let p := a - a % 8
    by_cases outside : p < 0x103000 ∨ 0x106000 ≤ p
    · exact outside_word h (a - a % 8) outside retAddr
    · apply ServicePlatformInitWarm.first h
      have base : p = 0x103000 ∨ p = 0x104000 ∨ p = 0x105000 := by unfold p at *; omega
      change p % 4096 = 0
      omega

theorem store_eq {ram : Bytes} {x y : XSt} (f : Frame (input ram) x)
    (g : Frame (input ram) y) (m : Bytes) :
    ServicePlatformStepMemory.store x y (backing ram m) =
      backing ram (ServicePlatformStepMemory.store x y m) := by
  funext a
  unfold ServicePlatformStepMemory.store backing
  by_cases same : byte x a = byte y a
  · simp only [same, ite_true]
  · simp only [ite_eq_right same]
    symm
    apply ite_eq_right
    intro inside
    have keep : Keep (a - a % 8) := by unfold Keep; omega
    exact same (by rw [byte, byte, f _ keep, g _ keep])

#print axioms seed_eq
#print axioms store_eq

end FormLang.Architecture.ServicePlatformUserSeed
