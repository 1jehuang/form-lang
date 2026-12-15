import FormLang.Architecture.ServicePlatformInstallSpec
import FormLang.Architecture.ServicePlatformInstallFrame
import FormLang.Architecture.ServicePlatformInstallTask

namespace FormLang.Architecture.ServicePlatformInstallOverlay
open BootByteWalk hiding put
open ServicePlatformInstallTask ServicePlatformInstallMemory
open ServicePlatformFirstWrites ServicePlatformIntDescriptor
open ServicePlatformInstallFrame ServicePlatformInstallStore

private theorem source (m : Bytes) (v : Nat) : target (patch m) v = target m v := by
  unfold target
  by_cases h : v < 32
  · simp (disch := omega) only [ite_eq_left h, readLE, ServicePlatformInstallTask.off]
  · simp only [ite_eq_right h]

private def byte (d : BootIDT.Descriptor) (i : Nat) : UInt8 :=
  let field := match i / 2 with
    | 0 => d.low
    | 1 => d.selector
    | 2 => d.attributes
    | _ => d.middle
  UInt8.ofNat (field / 256^(i%2))

private theorem writeByte (m : Bytes) (p x f i : Nat) (d : BootIDT.Descriptor)
    (fields : d.low = x%65536 ∧ d.selector = 8 ∧ d.attributes = f ∧ d.middle = x/65536%65536)
    (small : i < 8) : gate m p x f (p+i) = byte d i := by
  obtain ⟨l,s,a,h⟩ := fields
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := omega) [gate, store, byte, l, s, a, h, ite_eq_right] <;>
    apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat',
      show 65536 = 256*256 by decide, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 256 ∣ 256*256 by decide), Nat.mod_mod]

private theorem hitByte (m : Bytes) (v i : Nat) (vec : v ≤ 32 ∨ v = 128 ∨ v = 129)
    (small : i < 8) : installed (patch m) (0x102000+16*v+i) =
    byte (BootIDT.built (ServicePlatformSnapshot.image m m) PairedImage.idtSetup
      (0x102000+16*v)) i := by
  have frame := ServicePlatformInstallFrame.exact (patch m) v i vec small
  dsimp only at frame
  rw [frame, source]
  exact writeByte _ _ _ _ _ _ (ServicePlatformInstallSpec.spec m v vec) small

/-- The last startup CALL supersedes the temporary return addresses. -/
theorem exact (m : Bytes) : put (installed (patch m)) 0x10cf48 0x10011b =
    put (overlay m (patch m)) 0x10cf48 0x10011b := by
  funext a
  unfold put
  split
  · rfl
  next outside =>
    unfold overlay
    dsimp only
    split
    · next hit =>
        let v := (a-0x102000)/16
        let i := (a-0x102000)%16
        have vec : v ≤ 32 ∨ v = 128 ∨ v = 129 := hit.2.1
        have small : i < 8 := hit.2.2
        have eq : a = 0x102000+16*v+i := by unfold v i; omega
        have h := hitByte m v i vec small
        rw [← eq] at h
        exact h
    · apply other _ _ (by omega)
      intro v vec
      omega

#print axioms exact
end FormLang.Architecture.ServicePlatformInstallOverlay
