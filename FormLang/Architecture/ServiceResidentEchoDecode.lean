import FormLang.Architecture.ServiceResidentEchoDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Only the encodings present in the inline loop, the non-idle reader and
its callers. Branch offsets are signed displacements from fallthrough. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 0 < k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x48::0x83::0xec::0x28::_ => some (.down, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x4c::0x89::0x64::0x24::0x18::_ => some (.save12, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x4c::0x8d::0x24::0x37::_ => some (.end, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x85::0xf6::_ => some (.testLength, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x74::0x7f::_ => some (.je false 127, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x89::0x6c::0x24::0x10::_ => some (.saveBP, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x89::0xd6::_ => some (.mode, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x89::0xfd::_ => some (.dest, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xba::0xfd::0x03::0x00::0x00::_ => some (.status, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.error, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x25::_ => some (.jne false 37, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xa8::0x01::_ => some (.ready, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x4e::_ => some (.jne false 78, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xb9::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x85::0xf6::_ => some (.idle, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0x13::_ => some (.je false 19, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xeb::0x2f::_ => some (.jmp false 47, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x00::_ => some (.nop, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0x09::_ => some (.jne false 9, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x32::_ => some (.jne false 50, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xe9::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0xed::_ => some (.jne true 19, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x8b::0x6c::0x24::0x10::_ => some (.restoreBP, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x31::0xc0::_ => some (.fail, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x4c::0x8b::0x64::0x24::0x18::_ => some (.restore12, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xc4::0x28::_ => some (.up, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xc3::_ => some (.ret, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x48::0x83::0xc5::0x01::_ => some (.bumpBP, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xba::0xf8::0x03::0x00::0x00::_ => some (.data, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x31::0xf6::_ => some (.clear, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x88::0x45::0xff::_ => some (.storeBP, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x4c::0x39::0xe5::_ => some (.cmpBP, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0x90::_ => some (.jne true 112, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xb8::0x01::0x00::0x00::0x00::_ => some (.one, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0xba::_ => some (.jmp true 70, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x8d::0x7c::0x24::0x40::_ => some (.destN, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x8d::0x74::0x24::0x48::_ => some (.endN, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x0d::_ => some (.jmp false 13, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x3c::_ => some (.jne false 60, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0x2d::0xfd::0xff::0xff::_ => some (.je true 723, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x74::0xe9::_ => some (.je true 23, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0x1e::0xfd::0xff::0xff::_ => some (.jmp true 738, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xc7::0x01::_ => some (.bumpDI, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x88::0x47::0xff::_ => some (.storeDI, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x39::0xf7::_ => some (.cmpDI, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0xa7::_ => some (.jne true 89, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x8b::0x05::0x6d::0xc9::0xff::0xff::_ => some (.fetchWord 13971, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x39::0x44::0x24::0x40::_ => some (.compare 64, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0x85::0xd6::0xfc::0xff::0xff::_ => some (.jne true 810, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x31::0xd2::_ => some (.zero, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xbe::0x08::0x00::0x00::0x00::_ => some (.eight, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe8::0x0e::0xf6::0xff::0xff::_ => some (.call true 2546, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x85::0xc0::_ => some (.testAX, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0xc2::0xfc::0xff::0xff::_ => some (.je true 830, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0x8b::0x05::0x3f::0xc9::0xff::0xff::_ => some (.fetchWord 14017, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x39::0x44::0x24::0x48::_ => some (.compare 72, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0x85::0xb0::0xfc::0xff::0xff::_ => some (.jne true 848, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0x8d::0x7c::0x24::0x3b::_ => some (.destO, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xbe::0x01::0x00::0x00::0x00::_ => some (.size, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe8::0xe3::0xf5::0xff::0xff::_ => some (.call true 2589, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0x84::0x97::0xfc::0xff::0xff::_ => some (.je true 873, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x40::0x3a::0x6c::0x24::0x3b::_ => some (.compareOwner, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0x85::0x8c::0xfc::0xff::0xff::_ => some (.jne true 884, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x89::0xe9::_ => some (.owner, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xd3::0xe0::_ => some (.shift, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xf7::0xd0::_ => some (.invert, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x41::0x21::0xc5::_ => some (.remove, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x85::0x3c::0xfa::0xff::0xff::_ => some (.jne true 1476, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | _ => none

def decode (bs : List UInt8) : Option (Op × Nat) :=
  (checked bs).map fun (op, k) => (op, k.val)

theorem decode_width {bs op k} (h : decode bs = some (op,k)) :
    0 < k ∧ k ≤ 12 ∧ k ≤ bs.length := by
  obtain ⟨⟨_, w⟩, _, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact w.property

def fetch (m : Prime.Mem) (pc : Nat) := decode (ServiceLoader.block (Prime.image m) pc 12)

#print axioms decode_width

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
