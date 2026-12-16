import FormLang.Architecture.ServiceResidentGateDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
/-- Only the linked encodings. Branch operands are displacements from the
next PC. Success includes a witness that all instruction bytes were read. -/
private def decodeChecked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x48::0x83::0xf8::0x01::_ => some (.found, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x85::0x22::0x02::0x00::0x00::_ => some (.jne 546, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0x8b::0x04::0x25::0xe0::0x01::0x60::0x00::_ => some (.cursor, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x48::0x8d::0x68::0xc0::_ => some (.offset, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x83::0xfd::0x3f::_ => some (.range, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x87::0x0c::0x02::0x00::0x00::_ => some (.ja 524, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x49::0x89::0xc1::_ => some (.copy, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x41::0x83::0xe1::0x03::_ => some (.align, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x85::0xff::0x01::0x00::0x00::_ => some (.jne 511, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0xc1::0xed::0x02::_ => some (.divide, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x41::0x0f::0xb7::0xd5::_ => some (.mask, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0xa3::0xea::_ => some (.bit, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x83::0xee::0x01::0x00::0x00::_ => some (.jae 494, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0x8d::0x50::0x40::_ => some (.index, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x83::0x3c::0xc5::0x00::0x02::0x60::0x00::0x01::_ => some (.flag, ⟨9, by decide, by decide, Nat.le_add_left 9 _⟩)
  | 0x0f::0x85::0xdb::0x01::0x00::0x00::_ => some (.jne 475, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0xc7::0x04::0xd5::0x00::0x00::0x60::0x00::0x00::0x00::0x00::0x00::_ => some (.clear, ⟨12, by decide, by decide, Nat.le_add_left 12 _⟩)
  | _ => none

def decode (bs : List UInt8) : Option (Op × Nat) :=
  (decodeChecked bs).map fun (op, k) => (op, k.val)

theorem decode_width {bs op k} (p : decode bs = some (op,k)) :
    1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length := by
  unfold decode at p
  obtain ⟨⟨_, w⟩, _, h⟩ := Option.map_eq_some_iff.mp p
  cases h
  exact w.property

def fetch (m : Prime.Mem) (pc : Nat) := decode (ServiceLoader.block (Prime.image m) pc 12)

#print axioms decode_width

end FormLang.Architecture.ServiceResidentWitnessElf.Gate