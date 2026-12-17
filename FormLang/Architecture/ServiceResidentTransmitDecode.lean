import FormLang.Architecture.ServiceResidentTransmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Exact encodings in the three linked ranges, with signed displacements
relative to the fallthrough PC. Truncations cannot supply a hidden byte. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 0 < k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0xbf::0x08::0xb4::0x11::0x00::_ => some (.nonce, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xb9::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x11::_ => some (.jmp false 17, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x40::0x00::_ => some (.nop, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xa8::0x20::_ => some (.testTx, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x15::_ => some (.jne false 21, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xe9::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x84::0x17::0xff::0xff::0xff::_ => some (.je true 233, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x89::0xda::_ => some (.status, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xec::_ => some (.je true 20, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0x0b::0xff::0xff::0xff::_ => some (.jmp true 245, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xc7::0x01::_ => some (.bumpDI, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x44::0x89::0xe2::_ => some (.data, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0xb6::0x47::0xff::_ => some (.loadDI, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xee::_ => some (.output, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x48::0x81::0xff::0x10::0xb4::0x11::0x00::_ => some (.endNonce, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0xc7::_ => some (.jne true 57, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xbf::0x00::0xb4::0x11::0x00::_ => some (.number, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x13::_ => some (.jmp false 19, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x0f::0x1f::0x44::0x00::0x00::_ => some (.nop, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x0f::0x84::0xd7::0xfe::0xff::0xff::_ => some (.je true 297, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0xcb::0xfe::0xff::0xff::_ => some (.jmp true 309, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x81::0xff::0x08::0xb4::0x11::0x00::_ => some (.endNumber, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0xc5::_ => some (.jne true 59, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xeb::0x10::_ => some (.jmp false 16, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x00::_ => some (.nop, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x84::0x9f::0xfe::0xff::0xff::_ => some (.je true 353, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0x93::0xfe::0xff::0xff::_ => some (.jmp true 365, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x89::0xe8::_ => some (.owner, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xeb::0x17::_ => some (.jmp false 23, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x2e::0x0f::0x1f::0x84::0x00::0x00::0x00::0x00::0x00::_ => some (.nop, ⟨10, by decide, by decide, Nat.le_add_left 10 _⟩)
  | 0x0f::0x84::0x6f::0xfe::0xff::0xff::_ => some (.je true 401, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0x63::0xfe::0xff::0xff::_ => some (.jmp true 413, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x89::0xf0::_ => some (.tag, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0x3f::0xfe::0xff::0xff::_ => some (.je true 449, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0x33::0xfe::0xff::0xff::_ => some (.jmp true 461, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x44::0x89::0xc0::_ => some (.value, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x89::0xe9::_ => some (.index, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0xc1::0xe1::0x04::_ => some (.shift, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x8d::0xb1::0x00::0xb8::0x11::0x00::_ => some (.epoch, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x4c::0x8d::0x81::0x08::0xb8::0x11::0x00::_ => some (.endEpoch, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0xbf::0x40::0x42::0x0f::0x00::_ => some (.limitDI, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x75::0x4b::_ => some (.jne false 75, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xef::0x01::_ => some (.decDI, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x84::0xff::0xfd::0xff::0xff::_ => some (.je true 513, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0xf3::0xfd::0xff::0xff::_ => some (.jmp true 525, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xc6::0x01::_ => some (.bumpSI, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0xb6::0x46::0xff::_ => some (.loadSI, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x4c::0x39::0xc6::_ => some (.compare8, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0x95::_ => some (.jne true 107, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x8d::0xb1::0x08::0xb8::0x11::0x00::_ => some (.fuel, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x8d::0xb9::0x10::0xb8::0x11::0x00::_ => some (.endFuel, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0x34::_ => some (.jne false 52, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0x87::0xfd::0xff::0xff::_ => some (.je true 633, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0x7b::0xfd::0xff::0xff::_ => some (.jmp true 645, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x39::0xfe::_ => some (.compareDI, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0xad::_ => some (.jne true 83, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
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

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
