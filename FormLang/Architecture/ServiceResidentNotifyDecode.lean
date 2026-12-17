import FormLang.Architecture.ServiceResidentNotifyDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- Only the linked NEXT encodings. Each branch uses its signed displacement
relative to the following instruction; no target is chosen from an outcome. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0xbe::0xd3::0x07::0x10::0x00::_ =>
    some (.banner, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xbf::0x40::0x42::0x0f::0x00::_ =>
    some (.common .limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x13::_ =>
    some (.common (.jmp false 19), ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x0f::0x1f::0x44::0x00::0x00::_ =>
    some (.common .nop, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xa8::0x20::_ =>
    some (.common .testTx, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x70::_ =>
    some (.common (.jne false 112), ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xef::0x01::_ =>
    some (.common .dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x84::0x0b::0xf9::0xff::0xff::_ =>
    some (.common (.je true 1781), ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x89::0xda::_ =>
    some (.status3, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xec::_ =>
    some (.common .input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ =>
    some (.common .testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xec::_ =>
    some (.common (.je true 20), ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0xff::0xf8::0xff::0xff::_ =>
    some (.common (.jmp true 1793), ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xc6::0x01::_ =>
    some (.common .bump, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x44::0x89::0xe2::_ =>
    some (.data12, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0xb6::0x46::0xff::_ =>
    some (.common .load, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xee::_ =>
    some (.common .output, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x48::0x81::0xfe::0xd7::0x07::0x10::0x00::_ =>
    some (.cmpBanner, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0x85::0x66::0xff::0xff::0xff::_ =>
    some (.common (.jne true 154), ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xbe::0x00::0xb4::0x11::0x00::_ =>
    some (.common .count, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x14::_ =>
    some (.common (.jmp false 20), ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x80::0x00::0x00::0x00::0x00::_ =>
    some (.common .nop, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0x3d::_ =>
    some (.common (.jne false 61), ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0x6b::0xf8::0xff::0xff::_ =>
    some (.common (.je true 1941), ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xba::0xfd::0x03::0x00::0x00::_ =>
    some (.common .status, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x74::0xe9::_ =>
    some (.common (.je true 23), ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0x5c::0xf8::0xff::0xff::_ =>
    some (.common (.jmp true 1956), ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xba::0xf8::0x03::0x00::0x00::_ =>
    some (.common .data, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x81::0xfe::0x08::0xb4::0x11::0x00::_ =>
    some (.common .cmpCount, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0x9a::_ =>
    some (.common (.jne true 102), ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0xe9::0xf7::0xff::0xff::_ =>
    some (.common (.jmp true 2071), ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x8d::0x6c::0x24::0x3e::_ =>
    some (.lea, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xb9::0x01::0x00::0x00::0x00::_ =>
    some (.common .success, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | _ => none

def decode (bs : List UInt8) : Option (Op × Nat) :=
  (checked bs).map fun (op,k) => (op,k.val)

theorem decode_width {bs op k} (p : decode bs = some (op,k)) :
    1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length := by
  unfold decode at p
  obtain ⟨⟨_, w⟩, _, h⟩ := Option.map_eq_some_iff.mp p
  cases h
  exact w.property

def fetch (m : Prime.Mem) (pc : Nat) := decode (ServiceLoader.block (Prime.image m) pc 12)

example : decode [0x0f,0x84,0x0b,0xf9,0xff] = none := rfl
example : decode [0x44,0x89,0xe3] = none := rfl
example : decode [0x48,0x81,0xfe,0xd2,0x07,0x10,0] = none := rfl

#print axioms decode_width

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
