import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- A successful instruction consumes its entire encoding. The branch
operand is relative to the end of the instruction. -/
private def decodeChecked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x48::0x83::0x3d::0x4b::0xce::0xff::0xff::0xff::_ => some (.serial, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x0f::0x84::0xc1::0x01::0x00::0x00::_ => some (.je 449, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x89::0xea::_ => some (.owner, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x69::0xca::0x0f::0x01::0x00::0x00::_ => some (.scale, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0xb6::0xb1::0x00::0xc1::0x11::0x00::_ => some (.tag, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x40::0x80::0xfe::0x01::_ => some (.test, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x85::0x30::0x02::0x00::0x00::_ => some (.jne 560, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x0f::0xb6::0x81::0x02::0xc1::0x11::0x00::_ => some (.high, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0xb6::0x89::0x01::0xc1::0x11::0x00::_ => some (.low, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0xc1::0xe0::0x08::_ => some (.shift, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x01::0xc8::_ => some (.add, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x89::0xc0::_ => some (.narrow, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x83::0xe8::0x0c::_ => some (.sub, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x3d::0x00::0x01::0x00::0x00::_ => some (.cap, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x0f::0x87::0x0b::0x02::0x00::0x00::_ => some (.ja 523, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x4c::0x69::0xc5::0x0f::0x01::0x00::0x00::_ => some (.stride, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x41::0x0f::0xb6::0xb8::0x0e::0xc1::0x11::0x00::_ => some (.sizeHi, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x49::0x8d::0x88::0x03::0xc1::0x11::0x00::_ => some (.pointer, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x45::0x0f::0xb6::0x80::0x0d::0xc1::0x11::0x00::_ => some (.sizeLo, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0xc1::0xe7::0x08::_ => some (.upper, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x46::0x8d::0x1c::0x07::_ => some (.sum, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x4d::0x89::0xda::_ => some (.save, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x4c::0x39::0xd8::_ => some (.length, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x85::0xda::0x01::0x00::0x00::_ => some (.jne 474, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x44::0x0f::0xb6::0x41::0x08::_ => some (.readMode, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x41::0x80::0xf8::0x01::_ => some (.mode, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x87::0xcb::0x01::0x00::0x00::_ => some (.ja 459, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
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

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
