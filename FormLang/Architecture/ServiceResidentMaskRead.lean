import FormLang.Architecture.ServiceResidentMaskDefs
import FormLang.Architecture.ServiceResidentRawSites

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentPacked

theorem small (a b : UInt8) : word a b < 2^16 := by
  unfold word
  have ha : a.toNat < 256 := a.toNat_lt_size
  have hb : b.toNat < 256 := b.toNat_lt_size
  omega

theorem readback (x : XSt) (a b : UInt8) :
    Enroll.maskAt (store (store x 0x11afce a) 0x11afcf b).m.mem 0x11afce = word a b := by
  have image (y : XSt) (p : Nat) : (Prime.image y.m.mem p).toNat = Scrub.Low.byte y p := by
    simp [Prime.image, Scrub.Low.byte, cell]
    rfl
  erw [Enroll.maskAt, image, image, byte_store_ne _ _ _ _ (by decide), byte_store, byte_store]
  rfl

theorem subset (e : Nat) (a b : UInt8) :
    (((e % 2^32) ^^^ (2^32-1)) &&& word a b) = 0 ↔ word a b &&& e = word a b := by
  have fit : word a b < 2^32 := Nat.lt_trans (small a b) (by decide)
  have h := ServiceResident.Raw.subset (enabled := e % 2^32) (small a b)
  unfold ServiceResident.Abort.seed at h
  have trunc := Nat.and_mod_two_pow (a := word a b) (b := e) (n := 32)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left fit), Nat.mod_eq_of_lt fit] at trunc
  rwa [Nat.mod_eq_of_lt fit, ← trunc] at h

#print axioms small
#print axioms readback
#print axioms subset
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
