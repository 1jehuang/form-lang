import FormLang.Architecture.ServiceResidentIssueDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
/-- A successful decode consumes the full fixed encoding. Forward and
backward edges are relative to the end of the instruction. -/
private def decodeChecked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x4c::0x89::0x4c::0x24::0x08::_ => some (.saveNine, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x31::0xff::_ => some (.zeroIndex, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x45::0x89::0xc1::_ => some (.keepMode, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x41::0x89::0xf0::_ => some (.keepTag, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x89::0x54::0x24::0x10::_ => some (.saveOwner, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x89::0xce::_ => some (.point, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x31::0xd2::_ => some (.reset, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0xb6::0x04::0x3e::_ => some (.load, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x8d::0x0c::0xfd::0x00::0x00::0x00::0x00::_ => some (.offset, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x83::0xc7::0x01::_ => some (.advance, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0xd3::0xe0::_ => some (.shift, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x09::0xc2::_ => some (.mergeByte, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x83::0xff::0x08::_ => some (.compare, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x75::0xe5::_ => some (.back 27, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x89::0xd0::_ => some (.ticket, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x89::0xf1::_ => some (.restorePtr, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x8b::0x54::0x24::0x10::_ => some (.restoreOwner, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x44::0x89::0xc6::_ => some (.restoreTag, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x45::0x89::0xc8::_ => some (.restoreMode, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x4c::0x8b::0x4c::0x24::0x08::_ => some (.restoreNine, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xf8::0xff::_ => some (.terminal, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x84::0x79::0x01::0x00::0x00::_ => some (.je 377, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0xc1::0xe2::0x04::_ => some (.stride, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x3b::0x82::0x00::0xb8::0x11::0x00::_ => some (.epoch, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0x85::0x68::0x01::0x00::0x00::_ => some (.jne 360, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x45::0x84::0xc0::_ => some (.mode, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x85::0xab::0x04::0x00::0x00::_ => some (.jne 1195, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0x8b::0xb2::0x08::0xb8::0x11::0x00::_ => some (.fuel, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x4c::0x39::0xde::_ => some (.length, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x82::0x02::0x03::0x00::0x00::_ => some (.jb 770, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0x83::0xc0::0x01::_ => some (.inc, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x4c::0x29::0xde::_ => some (.sub, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x89::0x82::0x00::0xb8::0x11::0x00::_ => some (.putEpoch, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x89::0xb2::0x08::0xb8::0x11::0x00::_ => some (.putFuel, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x31::0xf6::_ => some (.clearStatus, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x45::0x31::0xc0::_ => some (.clearMode, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xe9::0x4b::0xfe::0xff::0xff::_ => some (.jump 437, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe9::0xa6::0xfc::0xff::0xff::_ => some (.jump 858, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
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

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
