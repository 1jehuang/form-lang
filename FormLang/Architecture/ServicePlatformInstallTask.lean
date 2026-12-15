import FormLang.Architecture.ServicePlatformInstallStore
import FormLang.Architecture.BootTSS

namespace FormLang.Architecture.ServicePlatformInstallTask
open BootByteWalk ServicePlatformSnapshot PairedImage
open Sys.KBootPages (le)

private def put (m : Bytes) (a v : Nat) : Bytes := fun j =>
  if j = a then UInt8.ofNat v else m j

private def moves (m : Bytes) : Bytes :=
  let eax := le taskSetup 1 4
  let m := ServicePlatformInstallStore.store m (le taskSetup 9 4) eax
  let shifted := eax / 2^(le taskSetup 15 1)
  let m := put m (le taskSetup 19 4) shifted
  put m (le taskSetup 26 4) (shifted / 256)

private def slot := le taskDesc 18 4 + le taskSetup 32 2

def patch (m : Bytes) : Bytes := put (moves m) (slot+5) 0x8b

/-- Seven pinned instructions: MOV EAX, store AX, SHR, store AL, store AH,
MOV AX, LTR. Assume the earlier LGDT remains effective and no interference.
BootTSS checks the pinned GDTR, selector and available descriptor (0x89).
Read the patched base before marking it busy. No physical LTR claim. -/
def run (pc : Nat) (code desc : List UInt8) (ram : Bytes) : Option (Nat × Nat × Bytes) := do
  guard (pc == 0x100058 && code == taskSetup.data.toList &&
    desc == ServiceLoader.block ram 0x101098 22 && desc == taskDesc.data.toList &&
    (BootTSS.loadTR lgdt taskSetup taskDesc).isSome)
  let m := moves ram
  let base := readLE m (slot+2) 3 + 2^24 * readLE m (slot+7) 5
  return (pc + code.length, base, patch ram)

theorem off (ram : Bytes) (a : Nat) (out : a < 0x10109a ∨ 0x1010a0 ≤ a) :
    patch ram a = ram a := by
  change put (put (put (ServicePlatformInstallStore.store ram 0x10109a 0x1010c0)
    0x10109c 16) 0x10109f 0) 0x10109d 0x8b a = _
  simp (disch := omega) only [put, ServicePlatformInstallStore.store, ite_eq_right]

private theorem slice (ram : Bytes) (a n : Nat) (w : Window a (a+n)) (hi : a+n ≤ 0x19000) :
    ServiceLoader.block ram (0xff000+a) n = ((image ram ram).extract a (a+n)).data.toList := by
  apply ServiceLoader.block_eq
  · rw [size]; omega
  intro j hj
  unfold Window at w
  rw [Nat.add_assoc, read ram ram (a+j) (by unfold Window; omega), physical, ite_eq_left (by omega)]

private theorem high (ram : Bytes) (d : ServiceLoader.block ram 0x101098 22 = taskDesc.data.toList) :
    readLE (moves ram) (slot+8) 4 = 0 := by
  have byte (i : Nat) (hi : i < 22) : ram (0x101098+i) = taskDesc.data.toList[i]?.getD 0 := by
    rw [← d, ServiceLoader.block, getElem?_pos _ _ (by simpa), Option.getD_some, List.getElem_ofFn]
  change readLE ram 0x1010a0 4 = 0
  rw [readLE, readLE, readLE, readLE, byte 8 (by decide), byte 9 (by decide),
    byte 10 (by decide), byte 11 (by decide)]
  rfl

theorem run_at {initial ram} (h : ServicePlatform.Handoff initial ram) :
    run 0x100058 (ServiceLoader.block ram 0x100058 37) (ServiceLoader.block ram 0x101098 22) ram =
      some (0x10007d,0x1010c0,patch ram) := by
  obtain ⟨_,c,d,_,_⟩ := task_sites (admitted h ram).1
  have code : ServiceLoader.block ram 0x100058 37 = taskSetup.data.toList := (slice ram 0x1058 37 (by decide) (by decide)).trans
    (congrArg (fun b : ByteArray => b.data.toList) c)
  have desc : ServiceLoader.block ram 0x101098 22 = taskDesc.data.toList := (slice ram 0x2098 22 (by decide) (by decide)).trans
    (congrArg (fun b : ByteArray => b.data.toList) d)
  unfold run
  rw [code, desc]
  have valid : (BootTSS.loadTR lgdt taskSetup taskDesc).isSome = true := by decide +kernel
  simp only [valid, beq_self_eq_true, Bool.and_self]
  have upper : readLE (moves ram) (slot+7) 5 = 0 := by
    rw [readLE, show slot+7+1 = slot+8 from rfl, high ram desc]
    rfl
  rw [upper]
  have lower : readLE (moves ram) (slot+2) 3 = 0x1010c0 := by
    change readLE (put (put (ServicePlatformInstallStore.store ram 0x10109a 0x1010c0)
      0x10109c 16) 0x10109f 0) 0x10109a 3 = _
    simp [readLE, put, ServicePlatformInstallStore.store]
  rw [lower]
  rfl

end FormLang.Architecture.ServicePlatformInstallTask
