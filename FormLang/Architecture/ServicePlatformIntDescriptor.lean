import FormLang.Architecture.ServicePlatformSnapshot
import FormLang.Architecture.BootIDT

namespace FormLang.Architecture.ServicePlatformIntDescriptor
open BootByteWalk BootIDT

private def encode (d : Descriptor) (i : Nat) : UInt8 :=
  let field := match i / 2 with
    | 0 => d.low
    | 1 => d.selector
    | 2 => d.attributes
    | _ => d.middle
  UInt8.ofNat (field / 256^(i%2))

/-- Project the successful paired gate-writer calls. The setup template is
certified on the handoff snapshot, but untouched bytes come from live RAM. -/
def overlay (ram m : Bytes) : Bytes := fun a =>
  let v := (a-0x102000)/16
  let i := (a-0x102000)%16
  if 0x102000 ≤ a ∧ (v ≤ 32 ∨ v = 128 ∨ v = 129) ∧ i < 8 then
    encode (built (ServicePlatformSnapshot.image ram ram) PairedImage.idtSetup
      (0x102000+16*v)) i
  else m a

theorem off (ram m : Bytes) (a : Nat) (outside : a < 0x102000 ∨ 0x102820 ≤ a) :
    overlay ram m a = m a := by
  unfold overlay
  exact ite_eq_right (by omega)

theorem local_eq (ram m n : Bytes) (a : Nat) (same : m a = n a) :
    overlay ram m a = overlay ram n a := by
  simp only [overlay, same]

theorem high (ram m : Bytes) (v i : Nat) (lo : 8 ≤ i) (hi : i < 16) :
    overlay ram m (0x102000+16*v+i) = m (0x102000+16*v+i) := by
  unfold overlay
  exact ite_eq_right (by omega)

def read (m : Bytes) (p : Nat) : Descriptor :=
  ⟨readLE m p 2, readLE m (p+2) 2, readLE m (p+4) 2, readLE m (p+6) 2, word m (p+8)⟩

private theorem upper (ram : Bytes)
    (y : (ServicePlatformSnapshot.image ram ram).extract 0x3808 0x3810 = PairedImage.zeroHigh) :
    word (overlay ram ram) 0x102808 = 0 := by
  have byte (i : Nat) (hi : i < 8) : overlay ram ram (0x102808+i) = 0 := by
    rw [show 0x102808+i = 0x102000+16*128+(8+i) by omega, high _ _ _ _ (by omega) (by omega)]
    have ha : ServicePlatformSnapshot.Window (0x3808+i) (0x3808+i+1) := by
      unfold ServicePlatformSnapshot.Window; omega
    have eq := ServicePlatformSnapshot.read ram ram _ ha
    rw [ServicePlatformSnapshot.physical, ite_eq_left (by omega), ← Nat.add_assoc,
      getElem?_pos _ _ (by rw [ServicePlatformSnapshot.size]; omega), Option.getD_some] at eq
    have bound : i < ((ServicePlatformSnapshot.image ram ram).extract 0x3808 0x3810).size := by
      rw [y]; exact hi
    have z : ∀ j : Fin 8, PairedImage.zeroHigh[j.val] = 0 := by decide +kernel
    have zero : ((ServicePlatformSnapshot.image ram ram).extract 0x3808 0x3810)[i] = 0 := by
      simp only [y]; exact z ⟨i,hi⟩
    rw [ByteArray.getElem_extract, eq] at zero
    rw [← Nat.add_assoc]
    exact zero
  have chunk (n i : Nat) (h : i+n ≤ 8) : readLE (overlay ram ram) (0x102808+i) n = 0 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [readLE, byte _ (by omega), Nat.add_assoc, ih _ (by omega)]; rfl
  exact chunk 8 0 (by decide)

theorem descriptor {initial ram} (h : ServicePlatform.Handoff initial ram) :
    read (overlay ram ram) 0x102800 = ⟨0x229,8,0xee00,16,0⟩ := by
  obtain ⟨_,_,_,t,y,e⟩ := PairedImage.idt_sites (ServicePlatformSnapshot.admitted h ram).1
  have d := desc_of_sites PairedImage.idtSetup (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t y e .yield
  let bytes := encode (built (ServicePlatformSnapshot.image ram ram) PairedImage.idtSetup
    (0x102000+16*BootGate.vector .yield))
  change Descriptor.mk (readLE bytes 0 2) (readLE bytes 2 2) (readLE bytes 4 2)
    (readLE bytes 6 2) (word (overlay ram ram) 0x102808) = _
  unfold bytes
  rw [d, upper ram y]
  rfl

end FormLang.Architecture.ServicePlatformIntDescriptor
