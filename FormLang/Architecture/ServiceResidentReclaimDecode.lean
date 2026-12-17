import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- Exact linked x86-64 forms, including immediates and displacements. -/
private def decodeChecked : (bs : List UInt8) → Option (Op × {k : Nat // 0 < k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x48::0x8b::0x7c::0x24::0x18::_ => some (.pointer, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xbe::0x00::0x01::0x00::0x00::_ => some (.count, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x89::0x44::0x24::0x10::_ => some (.saveAX, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x89::0x54::0x24::0x08::_ => some (.saveDX, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe8::0x94::0x1f::0xfe::0xff::_ => some (.call, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x44::0x0f::0xb6::0x44::0x24::0x27::_ => some (.mode, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x4c::0x8b::0x4c::0x24::0x28::_ => some (.index, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x8b::0x44::0x24::0x10::_ => some (.ax, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x8b::0x54::0x24::0x08::_ => some (.dx, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x2e::_ => some (.jump, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x49::0x83::0xc1::0x01::_ => some (.inc, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x49::0x81::0xf9::0x00::0x01::0x00::0x00::_ => some (.limit, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0x84::0x90::0x02::0x00::0x00::_ => some (.done, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x4a::0x83::0x3c::0xcd::0x00::0xb9::0x11::0x00::0x00::_ => some (.test, ⟨9, by decide, by decide, Nat.le_add_left 9 _⟩)
  | 0x74::0xe4::_ => some (.back, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x44::0x89::0xf1::_ => some (.fail, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xe9::0xcc::0xfc::0xff::0xff::_ => some (.stop, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | _ => none

def decode (bs : List UInt8) : Option (Op × Nat) :=
  (decodeChecked bs).map fun (op, k) => (op, k.val)

theorem decode_width {bs op k} (h : decode bs = some (op,k)) :
    0 < k ∧ k ≤ 12 ∧ k ≤ bs.length := by
  unfold decode at h
  obtain ⟨⟨_, w⟩, _, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact w.property

def fetch (m : Prime.Mem) (pc : Nat) := decode (ServiceLoader.block (Prime.image m) pc 12)

#print axioms decode_width

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim