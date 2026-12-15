import FormLang.Architecture.ServicePlatformInstallTask
import FormLang.Architecture.ServicePlatformInstallMemory

namespace FormLang.Architecture.ServicePlatformInstallReadback
open BootByteWalk ServicePlatformSnapshot PairedImage

/-- Read the patched descriptor after the IDT writes in the handoff memory model. -/
theorem task {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    let m := ServicePlatformInstallMemory.installed (ServicePlatformInstallTask.patch ram)
    readLE m 0x10109a 3 + 2^24 * readLE m 0x10109f 5 = 0x1010c0 ∧
    m 0x10109d = 0x8b ∧ (∀ a, 0x1010a0 ≤ a → a < 0x1010b8 → m a = ram a) := by
  intro m
  have low (a : Nat) (ha : a < 0x102000) : m a = ServicePlatformInstallTask.patch ram a :=
    ServicePlatformInstallMemory.low _ a ha
  have tail (a : Nat) (lo : 0x1010a0 ≤ a) (hi : a < 0x1010b8) : m a = ram a :=
    (low a (by omega)).trans (ServicePlatformInstallTask.off ram a (.inr lo))
  refine ⟨?_, (low _ (by decide)).trans (by rfl), tail⟩
  have high : readLE m 0x1010a0 4 = 0 := by
    have desc : ServiceLoader.block ram 0x101098 22 = taskDesc.data.toList := by
      rw [← (task_sites (admitted h ram).1).2.2.1]
      apply ServiceLoader.block_eq (off := 0x2098)
      · rw [size]; decide
      intro j hj
      rw [read ram ram _ (by unfold Window; omega), physical, ite_eq_left (by omega)]
      exact congrArg ram (by omega)
    have byte (i : Nat) (hi : i < 22) : ram (0x101098+i) = taskDesc.data.toList[i]?.getD 0 := by
      rw [← desc, ServiceLoader.block, getElem?_pos _ _ (by simpa), Option.getD_some, List.getElem_ofFn]
    simp (disch := decide) only [readLE, tail]
    rw [byte 8 (by decide), byte 9 (by decide), byte 10 (by decide), byte 11 (by decide)]
    rfl
  rw [show readLE m 0x10109f 5 = (m 0x10109f).toNat + 256 * readLE m 0x1010a0 4 by rfl, high]
  simp (disch := decide) only [readLE, low]
  rw [show ServicePlatformInstallTask.patch ram 0x10109a = 0xc0 by rfl,
    show ServicePlatformInstallTask.patch ram 0x10109b = 0x10 by rfl,
    show ServicePlatformInstallTask.patch ram 0x10109c = 0x10 by rfl,
    show ServicePlatformInstallTask.patch ram 0x10109f = 0 by rfl]
  rfl

#print axioms task
end FormLang.Architecture.ServicePlatformInstallReadback
