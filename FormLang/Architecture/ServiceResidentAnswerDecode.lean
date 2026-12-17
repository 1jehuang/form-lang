import FormLang.Architecture.ServiceResidentAnswerDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Exact linked x86-64 forms, including immediates and displacements. -/
private def decodeChecked : (bs : List UInt8) → Option (Op × {k : Nat // 0 < k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x48::0x69::0xc5::0x0f::0x01::0x00::0x00::_ => some (.scale, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0xc6::0x80::0x00::0xc1::0x11::0x00::0x00::_ => some (.tag, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x8d::0x90::0x0f::0xc2::0x11::0x00::_ => some (.limit, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x05::0x01::0xc1::0x11::0x00::_ => some (.cursor, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x66::0x66::0x2e::0x0f::0x1f::0x84::0x00::0x00::0x00::0x00::0x00::_ => some (.nop, ⟨11, by decide, by decide, Nat.le_add_left 11 _⟩)
  | 0xc6::0x00::0x00::_ => some (.left, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x83::0xc0::0x02::_ => some (.add, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xc6::0x40::0xff::0x00::_ => some (.right, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0x39::0xd0::_ => some (.cmp, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0xf0::_ => some (.again, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x83::0x05::0xb8::0xcb::0xff::0xff::0x01::_ => some (.serial, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x48::0x85::0xc0::_ => some (.ax, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0x58::_ => some (.result, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x85::0xd2::_ => some (.dx, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x85::0x6d::0xfd::0xff::0xff::_ => some (.badDX, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xbe::0x02::0x00::0x00::0x00::_ => some (.invalid, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe9::0xf1::0xfd::0xff::0xff::_ => some (.joinInvalid, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x83::0xe8::0x01::_ => some (.dec, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x0f::0x85::0x14::0xfd::0xff::0xff::_ => some (.badAX, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x48::0x81::0xfa::0xff::0x00::0x00::0x00::_ => some (.bound, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0x87::0x07::0xfd::0xff::0xff::_ => some (.large, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x41::0x89::0xd0::_ => some (.copy, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0xbe::0x03::0x00::0x00::0x00::_ => some (.ok, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xe9::0x88::0xfd::0xff::0xff::_ => some (.joinResult, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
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

end FormLang.Architecture.ServiceResidentWitnessElf.Answer