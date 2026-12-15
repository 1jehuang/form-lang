import FormLang.Architecture.ServiceResidentPackedBytes
import FormLang.Sys.KResident

/-! The resident submission array has sixteen 271-byte records. The two-byte
size uses the resident little-endian encoding. A submission writes a prefix,
not the padding. A clear writes the entire record. Neither needs assumptions
about the old bytes, including the ends shared with adjacent records. -/
namespace FormLang.Architecture.ServiceResidentPacked
open Backend.X64
open Scrub.Low (byte)

def base (i : Nat) : Nat := 0x11c100 + 271*i

def record (bs : List UInt8) : List UInt8 :=
  (1 :: Sys.KResident.putLE 2 bs.length) ++ bs

theorem record_length (bs : List UInt8) : (record bs).length = bs.length + 3 := rfl

def place (x : XSt) (i : Nat) (bs : List UInt8) : XSt := write x (base i) (record bs)

def clear (x : XSt) (i : Nat) : XSt := write x (base i) (List.replicate 271 0)

/-- Outside the array, whole memory cells are unchanged. Within the array,
compare individual bytes because adjacent records can share a cell. -/
structure Preserved (x y : XSt) (i : Nat) : Prop where
  regs : ∀ q, y.r q = x.r q
  word : ∀ a, x.m.mem a < W → y.m.mem a < W
  frame : ∀ a, (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → y.m.mem a = x.m.mem a
  other : ∀ j, j < 16 → j ≠ i → ∀ d, d < 271 → byte y (base j + d) = byte x (base j + d)

theorem Preserved.bank {x y : XSt} {i : Nat} (h : Preserved x y i) (j : Nat) (hj : j < 16) :
    y.m.mem (0x11b800 + 16*j) = x.m.mem (0x11b800 + 16*j) ∧
    y.m.mem (0x11b808 + 16*j) = x.m.mem (0x11b808 + 16*j) :=
  ⟨h.frame _ (by omega), h.frame _ (by omega)⟩

theorem preserved (x : XSt) (i : Nat) (bs : List UInt8) (hi : i < 16) (hs : bs.length ≤ 271) :
    Preserved x (write x (base i) bs) i := by
  refine ⟨write_regs _ _ _, write_word _ _ _, ?_, ?_⟩
  · intro a away
    apply write_frame
    intro q lo high
    unfold base at lo high
    unfold cell
    omega
  · intro j _ ne d hd
    apply byte_write_frame
    unfold base
    omega

structure Placed (x y : XSt) (i : Nat) (bs : List UInt8) : Prop where
  tag : byte y (base i) = 1
  count : byte y (base i + 1) + 256 * byte y (base i + 2) = bs.length
  payload : ∀ d (hd : d < bs.length), byte y (base i + 3 + d) = bs[d].toNat
  padding : ∀ d, 3 + bs.length ≤ d → d < 271 → byte y (base i + d) = byte x (base i + d)
  keep : Preserved x y i

/-- Only the tag, the size and the payload are installed. In particular, no
zero-fill or initialized-padding precondition is part of delivery. -/
theorem placed (x : XSt) (i : Nat) (bs : List UInt8) (hi : i < 16) (hs : bs.length ≤ 268) :
    Placed x (place x i bs) i bs := by
  have len := record_length bs
  refine ⟨?_, ?_, ?_, ?_, preserved x i (record bs) hi (by omega)⟩
  · exact byte_write x (base i) (record bs) 0 (by omega)
  · rw [place, byte_write _ _ _ 1 (by omega), byte_write _ _ _ 2 (by omega)]
    change (UInt8.ofNat bs.length).toNat + 256 * (UInt8.ofNat (bs.length / 256)).toNat = _
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    omega
  · intro d hd
    rw [place, record, write_append]
    exact byte_write _ _ bs d hd
  · intro d lo _
    apply byte_write_frame
    omega

structure Cleared (x y : XSt) (i : Nat) : Prop where
  zero : ∀ d, d < 271 → byte y (base i + d) = 0
  keep : Preserved x y i

private theorem zeros (x : XSt) (p n d : Nat) (hd : d < n) :
    byte (write x p (List.replicate n 0)) (p+d) = 0 := by
  rw [byte_write _ _ _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
  rfl

theorem cleared (x : XSt) (i : Nat) (hi : i < 16) : Cleared x (clear x i) i :=
  ⟨zeros x (base i) 271,
   preserved x i (List.replicate 271 0) hi (Nat.le_of_eq List.length_replicate)⟩

#print axioms placed
#print axioms cleared
#print axioms Preserved.bank
end FormLang.Architecture.ServiceResidentPacked
