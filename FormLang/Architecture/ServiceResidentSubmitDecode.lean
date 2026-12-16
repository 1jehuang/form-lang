import FormLang.Architecture.ServiceResidentSubmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- Only the linked encodings. Branch operands are displacements from the
next PC. Success includes a witness that all instruction bytes were read. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0xbf::0x03::0xc1::0x11::0x00::_ => some (.initPtr, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x41::0xba::0x00::0x04::0x60::0x00::_ => some (.initFlag, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x45::0x31::0xc9::_ => some (.initId, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x44::0x0f::0xa3::0xcd::_ => some (.bit, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x73::0x55::_ => some (.jae false 85, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x80::0x7f::0xfd::0x00::_ => some (.tag, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x85::0x72::0xff::0xff::0xff::_ => some (.jne true 142, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xbe::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x14::_ => some (.jmp false 20, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x00::_ => some (.nop, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xa8::0x01::_ => some (.testRx, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x85::0x94::0x02::0x00::0x00::_ => some (.jne false 660, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x83::0xee::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x84::0x57::0xff::0xff::0xff::_ => some (.je true 169, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x89::0xda::_ => some (.status, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xe8::_ => some (.je true 24, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0x4b::0xff::0xff::0xff::_ => some (.jmp true 181, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x49::0x83::0xc3::0x01::_ => some (.bump, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x44::0x89::0xe2::_ => some (.data, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x41::0x88::0x43::0xff::_ => some (.payload, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x4a::0x8d::0x04::0x07::_ => some (.endPtr, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x49::0x39::0xc3::_ => some (.donePtr, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x85::0xbf::0x02::0x00::0x00::_ => some (.jne false 703, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xc6::0x47::0xfd::0x01::_ => some (.publish, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x49::0xc7::0x02::0x01::0x00::0x00::0x00::_ => some (.flag, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x41::0x83::0xc1::0x01::_ => some (.nextId, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x49::0x83::0xc2::0x20::_ => some (.nextFlag, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x81::0xc7::0x0f::0x01::0x00::0x00::_ => some (.nextPtr, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x41::0x83::0xf9::0x10::_ => some (.endId, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x75::0x90::_ => some (.jne true 112, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x41::0x89::0xce::_ => some (.save, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xbe::0x40::0x00::0x00::0x00::_ => some (.off, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xbf::0x10::0x00::0x00::0x00::_ => some (.size, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe8::0xf0::0x06::0x00::0x00::_ => some (.call false 1776, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x88::0x47::0xfe::_ => some (.low, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xeb::0x13::_ => some (.jmp false 19, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x0f::0x1f::0x44::0x00::0x00::_ => some (.nop, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x75::0x15::_ => some (.jne false 21, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0xab::0xfc::0xff::0xff::_ => some (.je true 853, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x74::0xec::_ => some (.je true 20, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0x9f::0xfc::0xff::0xff::_ => some (.jmp true 865, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x88::0x47::0xff::_ => some (.high, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0xb6::0x57::0xfe::_ => some (.reload, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0xb6::0xc0::_ => some (.widen, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xc1::0xe0::0x08::_ => some (.shift, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x01::0xd0::_ => some (.plus, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x3d::0x0c::0x01::0x00::0x00::_ => some (.compare, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0x87::0x81::0xfc::0xff::0xff::_ => some (.ja true 895, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x85::0xc0::_ => some (.zero, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0x47::0xfd::0xff::0xff::_ => some (.je true 697, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x41::0x89::0xc0::_ => some (.length, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x49::0x89::0xfb::_ => some (.first, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xeb::0x15::_ => some (.jmp false 21, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x40::0x00::_ => some (.nop, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x85::0x15::0xfd::0xff::0xff::_ => some (.jne true 747, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x0f::0x84::0x57::0xfc::0xff::0xff::_ => some (.je true 937, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0x4b::0xfc::0xff::0xff::_ => some (.jmp true 949, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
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

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
