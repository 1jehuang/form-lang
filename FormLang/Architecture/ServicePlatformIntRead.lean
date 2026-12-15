import FormLang.Architecture.ServicePlatformIntDescriptor

namespace FormLang.Architecture.ServicePlatformIntRead
open BootByteWalk ServicePlatformIntDescriptor

def idtr (m : Bytes) : ByteArray := ⟨(ServiceLoader.block m 0x1010ae 10).toArray⟩

def select (m : Bytes) (v : Nat) : Option Nat :=
  BootIDT.select (idtr m) (read m) v true

private theorem sameReadAt (p : Nat) {m n : Bytes}
    (desc : ∀ a, p ≤ a → a < p+16 → m a = n a) :
    read m p = read n p := by
  have chunk (a k : Nat) (lo : p ≤ a) (hi : a+k ≤ p+16) :
      readLE m a k = readLE n a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => rw [readLE, readLE, desc _ lo (by omega), ih _ (by omega) (by omega)]
  unfold ServicePlatformIntDescriptor.read word
  rw [chunk _ _ (by omega) (by omega), chunk _ _ (by omega) (by omega),
    chunk _ _ (by omega) (by omega), chunk _ _ (by omega) (by omega),
    chunk _ _ (by omega) (by omega)]

theorem sameRead {m n : Bytes}
    (desc : ∀ a, 0x102800 ≤ a → a < 0x102810 → m a = n a) :
    read m 0x102800 = read n 0x102800 := by
  exact sameReadAt 0x102800 desc

private theorem operand {m : Bytes} {b : ByteArray} (sz : 0x20ae+10 ≤ b.size)
    (site : b.extract 0x20ae 0x20b8 = PairedImage.idtr)
    (bytes : ∀ j, j < 10 → m (0x1010ae+j) = b[0x20ae+j]?.getD 0) :
    idtr m = PairedImage.idtr := by
  unfold idtr
  rw [ServiceLoader.block_eq sz bytes, Array.toArray_toList]
  exact site

private theorem handoffOperand {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
    (reg : ∀ a, 0x1010ae ≤ a → a < 0x1010b8 → m a = ram a) :
    idtr m = PairedImage.idtr := by
  have site := (PairedImage.idt_sites (ServicePlatformSnapshot.admitted h ram).1).2.2.1
  have bytes : ∀ j, j < 10 → m (0x1010ae+j) =
      (ServicePlatformSnapshot.image ram ram)[0x20ae+j]?.getD 0 := by
    intro j hj
    rw [reg _ (by omega) (by omega), ServicePlatformSnapshot.read _ _ _
      (by unfold ServicePlatformSnapshot.Window; omega), ServicePlatformSnapshot.physical,
      ite_eq_left (by omega), ← Nat.add_assoc]
  exact operand (by rw [ServicePlatformSnapshot.size]; decide) site bytes

/-- Only the LIDT operand and the full yield gate must survive setup as specified.
The upper eight bytes are inherited from the certified handoff, not gate stores. -/
theorem lookup {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
    (reg : ∀ a, 0x1010ae ≤ a → a < 0x1010b8 → m a = ram a)
    (desc : ∀ a, 0x102800 ≤ a → a < 0x102810 → m a = overlay ram ram a) :
    idtr m = PairedImage.idtr ∧ read m 0x102800 = ⟨0x229,8,0xee00,16,0⟩ ∧
    select m 128 = some 0x100229 := by
  have r := handoffOperand h reg
  have d := (sameRead desc).trans (descriptor h)
  refine ⟨r,d,?_⟩
  unfold select BootIDT.select
  rw [r, show Sys.KBootPages.le PairedImage.idtr 2 8 + 16*128 = 0x102800 by decide +kernel, d]
  rfl

theorem exit_lookup {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
    (reg : ∀ a, 0x1010ae ≤ a → a < 0x1010b8 → m a = ram a)
    (desc : ∀ a, 0x102810 ≤ a → a < 0x102820 → m a = overlay ram ram a) :
    idtr m = PairedImage.idtr ∧ read m 0x102810 = ⟨0x232,8,0xee00,16,0⟩ ∧
    select m 129 = some 0x100232 := by
  have r := handoffOperand h reg
  have d := (sameReadAt 0x102810 desc).trans (exit_descriptor h)
  refine ⟨r,d,?_⟩
  unfold select BootIDT.select
  rw [r, show Sys.KBootPages.le PairedImage.idtr 2 8 + 16*129 = 0x102810 by decide +kernel, d]
  rfl

end FormLang.Architecture.ServicePlatformIntRead
