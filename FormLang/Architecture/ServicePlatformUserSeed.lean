import FormLang.Architecture.ServicePlatformStepStore
import FormLang.Architecture.ServicePlatformFirstWrites
import FormLang.Architecture.ServicePlatformInstallTask

namespace FormLang.Architecture.ServicePlatformUserSeed
open Backend.X64 BootByteWalk ServicePlatformInitBytes ServicePlatformInitInput ServicePlatformInitABI

/-- Normal form of task and gate installation followed by the startup CALL.
The GDT now includes the TSS base fields and the busy bit set by LTR. -/
def seed (ram : Bytes) := ServicePlatformFirstWrites.put
  (ServicePlatformIntDescriptor.overlay ram (ServicePlatformInstallTask.patch ram)) 0x10cf48 0x10011b

theorem seed_off (ram : Bytes) (a : Nat) (outside : a < 0x102000 ∨ 0x102820 ≤ a)
    (stack : a < 0x10cf48 ∨ 0x10cf50 ≤ a) (task : a < 0x10109a ∨ 0x1010a0 ≤ a) : seed ram a = ram a :=
  (ServicePlatformFirstWrites.off _ _ _ _ stack).trans
    ((ServicePlatformIntDescriptor.off _ _ _ outside).trans (ServicePlatformInstallTask.off ram a task))

private def physical (ram m : Bytes) : Bytes := fun a =>
  if 0x103000 ≤ a ∧ a < 0x106000 ∧ 8 ≤ a % 4096 then ram a else m a

private def taskData (ram m : Bytes) : Bytes := fun a =>
  if 0x10109a ≤ a ∧ a < 0x1010a0 then ServicePlatformInstallTask.patch ram a else m a

/-- A specification of the byte map relative to the warmed word projection.
It includes the installed gate bytes and the physical nonleading table entries. -/
def backing (ram m : Bytes) := ServicePlatformIntDescriptor.overlay ram (taskData ram (physical ram m))

theorem below (ram m : Bytes) (a : Nat) (lo : a < 0x103000)
    (task : a < 0x10109a ∨ 0x1010a0 ≤ a) :
    backing ram m a = ServicePlatformIntDescriptor.overlay ram m a :=
  ServicePlatformIntDescriptor.local_eq _ _ _ _ (by simp (disch := omega) only [taskData,physical,ite_eq_right])

theorem unchanged (ram m : Bytes) (a : Nat) (idt : a < 0x102000 ∨ 0x102820 ≤ a)
    (page : a < 0x103000 ∨ 0x106000 ≤ a ∨ a % 4096 < 8)
    (task : a < 0x10109a ∨ 0x1010a0 ≤ a) : backing ram m a = m a :=
  (ServicePlatformIntDescriptor.off _ _ _ idt).trans
    (by simp (disch := omega) only [taskData,physical,ite_eq_right])

private theorem outside_word {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram)
    (p : Nat) (outside : p < 0x103000 ∨ 0x106000 ≤ p) (ne : p ≠ 0x10cf48) :
    (input ram).m.mem p = word ram p := by
  refine ((ServicePlatformInitWarm.ready h).frame p outside).trans ?_
  have call : (ServicePlatformCall.after ram).m.mem p =
      if p = 0x10cf48 then 0x10011b else word ram p :=
    congrFun (ServicePlatformCall.issued h).mem p
  exact call.trans (ite_eq_right ne)

private theorem call_eq {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    ServicePlatformFirstWrites.put ram 0x10cf48 0x10011b = physical ram (byte (input ram)) := by
  funext a
  unfold physical
  split
  · exact ServicePlatformFirstWrites.off _ _ _ _ (by omega)
  · by_cases retAddr : a - a % 8 = 0x10cf48
    · symm
      apply readback
      rw [retAddr, ret h, ServicePlatformFirstWrites.readback]
    rw [ServicePlatformFirstWrites.off _ _ _ _ (by omega)]
    symm
    refine readback ram (input ram) a ?_
    let p := a - a % 8
    by_cases outside : p < 0x103000 ∨ 0x106000 ≤ p
    · exact outside_word h (a - a % 8) outside retAddr
    · apply ServicePlatformInitWarm.first h
      have base : p = 0x103000 ∨ p = 0x104000 ∨ p = 0x105000 := by unfold p at *; omega
      change p % 4096 = 0
      omega

theorem seed_eq {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    seed ram = backing ram (byte (input ram)) := by
  rw [backing, ← call_eq h]
  funext a
  by_cases outside : a < 0x10cf48 ∨ 0x10cf50 ≤ a
  · rw [seed,ServicePlatformFirstWrites.off _ _ _ _ outside]
    apply ServicePlatformIntDescriptor.local_eq
    rw [taskData,ServicePlatformFirstWrites.off _ _ _ _ outside]
    split
    · rfl
    · exact ServicePlatformInstallTask.off ram _ (by omega)
  · rw [ServicePlatformIntDescriptor.off _ _ _ (by omega)]
    simp (disch := omega) only [seed,taskData,ite_eq_right,ServicePlatformFirstWrites.put,ite_eq_left (by omega : 0x10cf48 ≤ a ∧ a < 0x10cf48+8)]

theorem local_eq (ram m n : Bytes) (a : Nat) (same : m a = n a) :
    backing ram m a = backing ram n a := by
  apply ServicePlatformIntDescriptor.local_eq
  simp only [taskData,physical,same]

theorem store_eq {ram : Bytes} {x y : XSt} (f : Frame (input ram) x)
    (g : Frame (input ram) y) (m : Bytes) :
    ServicePlatformStepMemory.store x y (backing ram m) =
      backing ram (ServicePlatformStepMemory.store x y m) := by
  funext a
  by_cases same : byte x a = byte y a
  · rw [ServicePlatformStepMemory.store,ite_eq_left same]
    apply local_eq
    simp only [ServicePlatformStepMemory.store, same, ite_true]
  · have changed : ¬Keep (a - a % 8) := fun keep =>
      same (by rw [byte, byte, f _ keep, g _ keep])
    unfold Keep at changed
    rw [unchanged ram (ServicePlatformStepMemory.store x y m) a (by omega) (by omega) (by omega)]
    simp only [ServicePlatformStepMemory.store,ite_eq_right same]

#print axioms seed_eq
#print axioms store_eq

end FormLang.Architecture.ServicePlatformUserSeed
