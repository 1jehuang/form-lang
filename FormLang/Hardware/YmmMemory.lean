import FormLang.Hardware.MemoryAccess
import FormLang.Hardware.RegisterFile

/-! Little-endian YMM transfers in sequential ordinary RAM. Physical addresses
are given in byte order, not necessarily contiguous or increasing. Readback
uses the same nonaliasing addresses with no intervening writes. -/
namespace FormLang.Hardware.YmmMemory
open RegisterFile MemoryAccess

/-- Lane zero occupies the low 64 bits, so `encode` writes it first. -/
def pack (v : Ymm) : Nat :=
  (((v 3 ++ v 2) ++ v 1) ++ v 0).toNat

/-- Split the low 256 bits into four qwords, least significant first. -/
def unpack (n : Nat) : Ymm := fun i =>
  (BitVec.ofNat 256 n).extractLsb' (64 * i.val) 64

theorem pack_lt (v : Ymm) : pack v < 2^256 :=
  (((v 3 ++ v 2) ++ v 1) ++ v 0).isLt

@[simp] theorem unpack_pack (v : Ymm) : unpack (pack v) = v := by
  funext i
  rw [unpack, pack, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have lanes : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases lanes with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [BitVec.extractLsb'_append_eq_of_le,
      BitVec.extractLsb'_append_eq_of_add_le] <;>
    exact BitVec.extractLsb'_eq_self

/-- For any transfer width, reading back distinct byte addresses recovers
exactly the low bytes of the stored natural number. -/
theorem decode_encode (mem : Ram) (ps : List Nat) (n : Nat) (unique : ps.Nodup) :
    decode (encode mem n ps) ps = n % 256^ps.length := by
  induction ps generalizing mem n with
  | nil => exact (Nat.mod_one n).symm
  | cons p ps ih =>
    obtain ⟨outside, rest⟩ := List.nodup_cons.mp unique
    rw [encode, decode, encode_frame _ _ _ _ outside, ih _ _ rest,
      List.length_cons, Nat.pow_succ', ite_eq_left rfl, UInt8.toNat_ofNat']
    exact Nat.mod_mul.symm

theorem readback (mem : Ram) (ps : List Nat) (v : Ymm) (size : ps.length = 32)
    (unique : ps.Nodup) : unpack (decode (encode mem (pack v) ps) ps) = v := by
  rw [decode_encode _ _ _ unique, size, Nat.mod_eq_of_lt (pack_lt v), unpack_pack]

end FormLang.Hardware.YmmMemory
