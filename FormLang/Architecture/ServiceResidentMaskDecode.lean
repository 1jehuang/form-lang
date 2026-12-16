import FormLang.Architecture.ServiceResidentMaskDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Only the linked encodings. Branch operands are displacements from the
next PC. Success includes a witness that all instruction bytes were read. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x89::0xda::_ => some (.status, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x5c::_ => some (.jne false 92, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xa8::0x01::_ => some (.testRx, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xbe::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x85::0xc9::_ => some (.phase, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0x0f::_ => some (.je false 15, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xeb::0x41::_ => some (.jmp false 65, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x90::_ => some (.nop, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x09::_ => some (.jne false 9, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x44::_ => some (.jne false 68, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xee::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0xf0::_ => some (.jne true 16, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x8b::0x5c::0x24::0x58::_ => some (.pop3, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x8b::0x6c::0x24::0x60::_ => some (.pop5, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x89::0xc8::_ => some (.result, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x4c::0x8b::0x64::0x24::0x68::_ => some (.pop12, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x4c::0x8b::0x6c::0x24::0x70::_ => some (.pop13, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x4c::0x8b::0x74::0x24::0x78::_ => some (.pop14, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x4c::0x8b::0xbc::0x24::0x80::0x00::0x00::0x00::_ => some (.pop15, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x48::0x81::0xc4::0x88::0x00::0x00::0x00::_ => some (.release, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0xc3::_ => some (.ret, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x75::0x10::_ => some (.jne false 16, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe8::0x75::0x21::0xfe::0xff::_ => some (.call true (0x11e484 - 0x1005f9), ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x74::0xf0::_ => some (.je true 16, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x31::0xc9::_ => some (.clear, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xeb::0xc1::_ => some (.jmp true 63, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x83::0xc5::0x01::_ => some (.bump, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x44::0x89::0xe2::_ => some (.data, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x88::0x45::0xff::_ => some (.store, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x8d::0x44::0x24::0x40::_ => some (.endPtr, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x39::0xc5::_ => some (.cmp, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0x82::_ => some (.jne true 126, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0xb7::0x6c::0x24::0x3e::_ => some (.load, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x44::0x89::0xf9::_ => some (.copy, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xf7::0xd1::_ => some (.invert, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x41::0x89::0xed::_ => some (.pin, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x21::0xe9::_ => some (.subset, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0xd4::_ => some (.jne true 44, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x85::0xed::_ => some (.testMask, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x84::0xc9::0x04::0x00::0x00::_ => some (.je false 1225, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | _ => none

def decode (bs : List UInt8) : Option (Op × Nat) :=
  (checked bs).map fun (op, k) => (op, k.val)

theorem decode_width {bs op k} (p : decode bs = some (op,k)) :
    1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length := by
  unfold decode at p
  obtain ⟨⟨_, w⟩, _, h⟩ := Option.map_eq_some_iff.mp p
  cases h
  exact w.property

def fetch (m : Prime.Mem) (pc : Nat) := decode (ServiceLoader.block (Prime.image m) pc 12)

#print axioms decode_width

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
