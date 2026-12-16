import FormLang.Architecture.ServiceResidentDoneDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Only the linked encodings. Branch operands are displacements from the
next PC. Success includes a witness that all instruction bytes were read. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0xbe::0xce::0x07::0x10::0x00::_ => some (.banner, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xbf::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x14::_ => some (.jmp false 20, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x00::_ => some (.nop, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xa8::0x20::_ => some (.testTx, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x85::0xc4::0x01::0x00::0x00::_ => some (.jne false 452, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x83::0xef::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x84::0xa7::0xfa::0xff::0xff::_ => some (.je true 1369, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xba::0xfd::0x03::0x00::0x00::_ => some (.status, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xe5::_ => some (.je true 27, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0x98::0xfa::0xff::0xff::_ => some (.jmp true 1384, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xc6::0x01::_ => some (.bump, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xba::0xf8::0x03::0x00::0x00::_ => some (.data, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0xb6::0x46::0xff::_ => some (.load, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xee::_ => some (.output, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x48::0x81::0xfe::0xd2::0x07::0x10::0x00::_ => some (.cmpBanner, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0x85::0x0f::0xfe::0xff::0xff::_ => some (.jne true 497, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xbe::0x00::0xb4::0x11::0x00::_ => some (.count, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x12::_ => some (.jmp false 18, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x44::0x00::0x00::_ => some (.nop, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x75::0x60::_ => some (.jne false 96, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0xb3::0xf8::0xff::0xff::_ => some (.je true 1869, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x74::0xe9::_ => some (.je true 23, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0xa4::0xf8::0xff::0xff::_ => some (.jmp true 1884, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x81::0xfe::0x08::0xb4::0x11::0x00::_ => some (.cmpCount, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0x85::0x75::0xff::0xff::0xff::_ => some (.jne true 139, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xb9::0x01::0x00::0x00::0x00::_ => some (.success, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe9::0x37::0xf8::0xff::0xff::_ => some (.jmp true 1993, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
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

-- Instruction starts in banner, loop and finish order, including padding.
example (tail : List UInt8) : decode (0xbe::0xce::0x07::0x10::0x00::tail) = some (.banner, 5) := rfl
example (tail : List UInt8) : decode (0xbf::0x40::0x42::0x0f::0x00::tail) = some (.limit, 5) := rfl
example (tail : List UInt8) : decode (0xeb::0x14::tail) = some (.jmp false 20, 2) := rfl
example (tail : List UInt8) : decode (0x0f::0x1f::0x00::tail) = some (.nop, 3) := rfl
example (tail : List UInt8) : decode (0xa8::0x20::tail) = some (.testTx, 2) := rfl
example (tail : List UInt8) : decode (0x0f::0x85::0xc4::0x01::0x00::0x00::tail) = some (.jne false 452, 6) := rfl
example (tail : List UInt8) : decode (0x83::0xef::0x01::tail) = some (.dec, 3) := rfl
example (tail : List UInt8) : decode (0x0f::0x84::0xa7::0xfa::0xff::0xff::tail) = some (.je true 1369, 6) := rfl
example (tail : List UInt8) : decode (0xba::0xfd::0x03::0x00::0x00::tail) = some (.status, 5) := rfl
example (tail : List UInt8) : decode (0xec::tail) = some (.input, 1) := rfl
example (tail : List UInt8) : decode (0xa8::0x1e::tail) = some (.testError, 2) := rfl
example (tail : List UInt8) : decode (0x74::0xe5::tail) = some (.je true 27, 2) := rfl
example (tail : List UInt8) : decode (0xe9::0x98::0xfa::0xff::0xff::tail) = some (.jmp true 1384, 5) := rfl
example (tail : List UInt8) : decode (0x48::0x83::0xc6::0x01::tail) = some (.bump, 4) := rfl
example (tail : List UInt8) : decode (0xba::0xf8::0x03::0x00::0x00::tail) = some (.data, 5) := rfl
example (tail : List UInt8) : decode (0x0f::0xb6::0x46::0xff::tail) = some (.load, 4) := rfl
example (tail : List UInt8) : decode (0xee::tail) = some (.output, 1) := rfl
example (tail : List UInt8) : decode (0x48::0x81::0xfe::0xd2::0x07::0x10::0x00::tail) = some (.cmpBanner, 7) := rfl
example (tail : List UInt8) : decode (0x0f::0x85::0x0f::0xfe::0xff::0xff::tail) = some (.jne true 497, 6) := rfl
example (tail : List UInt8) : decode (0xbe::0x00::0xb4::0x11::0x00::tail) = some (.count, 5) := rfl
example (tail : List UInt8) : decode (0xbf::0x40::0x42::0x0f::0x00::tail) = some (.limit, 5) := rfl
example (tail : List UInt8) : decode (0xeb::0x12::tail) = some (.jmp false 18, 2) := rfl
example (tail : List UInt8) : decode (0x0f::0x1f::0x44::0x00::0x00::tail) = some (.nop, 5) := rfl
example (tail : List UInt8) : decode (0xa8::0x20::tail) = some (.testTx, 2) := rfl
example (tail : List UInt8) : decode (0x75::0x60::tail) = some (.jne false 96, 2) := rfl
example (tail : List UInt8) : decode (0x83::0xef::0x01::tail) = some (.dec, 3) := rfl
example (tail : List UInt8) : decode (0x0f::0x84::0xb3::0xf8::0xff::0xff::tail) = some (.je true 1869, 6) := rfl
example (tail : List UInt8) : decode (0xba::0xfd::0x03::0x00::0x00::tail) = some (.status, 5) := rfl
example (tail : List UInt8) : decode (0xec::tail) = some (.input, 1) := rfl
example (tail : List UInt8) : decode (0xa8::0x1e::tail) = some (.testError, 2) := rfl
example (tail : List UInt8) : decode (0x74::0xe9::tail) = some (.je true 23, 2) := rfl
example (tail : List UInt8) : decode (0xe9::0xa4::0xf8::0xff::0xff::tail) = some (.jmp true 1884, 5) := rfl
example (tail : List UInt8) : decode (0x48::0x83::0xc6::0x01::tail) = some (.bump, 4) := rfl
example (tail : List UInt8) : decode (0xba::0xf8::0x03::0x00::0x00::tail) = some (.data, 5) := rfl
example (tail : List UInt8) : decode (0x0f::0xb6::0x46::0xff::tail) = some (.load, 4) := rfl
example (tail : List UInt8) : decode (0xee::tail) = some (.output, 1) := rfl
example (tail : List UInt8) : decode (0x48::0x81::0xfe::0x08::0xb4::0x11::0x00::tail) = some (.cmpCount, 7) := rfl
example (tail : List UInt8) : decode (0x0f::0x85::0x75::0xff::0xff::0xff::tail) = some (.jne true 139, 6) := rfl
example (tail : List UInt8) : decode (0xb9::0x01::0x00::0x00::0x00::tail) = some (.success, 5) := rfl
example (tail : List UInt8) : decode (0xe9::0x37::0xf8::0xff::0xff::tail) = some (.jmp true 1993, 5) := rfl

#print axioms decode_width

end FormLang.Architecture.ServiceResidentWitnessElf.Done
