import FormLang.Architecture.ServiceResidentPrimeDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

/-- Only the fixed startup encodings. Bytes after the instruction are ignored. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0xe8::0x86::0xdd::1::0::_ => some (.call, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xb8::0::0::0x60::0::_ => some (.base, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0x1f::0x44::0::0::_ => some (.nop, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x66::0x66::0x2e::0x0f::0x1f::0x84::0::0::0::0::0::_ => some (.nop, ⟨11, by decide, by decide, Nat.le_add_left 11 _⟩)
  | 0x48::0xc7::0::0::0::0::0::_ => some (.first, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x83::0xc0::0x10::_ => some (.bump, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x48::0xc7::0x40::0xf8::0::0::0::0::_ => some (.second, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x48::0x3d::0::0x10::0x60::0::_ => some (.cmpEnd, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x75::0xe5::_ => some (.again, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0xc7::4::0x25::0xe0::1::0x60::0::0x7c::0::0::0::_ => some (.cursor, ⟨12, by decide, by decide, Nat.le_add_left 12 _⟩)
  | 0xba::0x18::2::0x60::0::_ => some (.target, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x31::0xc0::_ => some (.zero, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x80::0::0::0::0::_ => some (.nop, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x83::0xc0::1::_ => some (.inc, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x83::0xc2::0x20::_ => some (.stride, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x89::0xc1::_ => some (.copy, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xe1::0x0f::_ => some (.mask, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x8d::0x0c::0x8d::0x40::0::0::0::_ => some (.lea, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x48::0x89::0x4a::0xe0::_ => some (.store, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x83::0xf8::0x10::_ => some (.cmpCount, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0xe3::_ => some (.back, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xbf::0xc0::7::0x10::0::_ => some (.greeting, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | _ => none

def decode (bs : List UInt8) : Option (Op × Nat) :=
  (checked bs).map fun (op, k) => (op, k.val)

theorem decode_width {bs op k} (p : decode bs = some (op,k)) :
    1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length := by
  unfold decode at p
  obtain ⟨⟨_, w⟩, _, h⟩ := Option.map_eq_some_iff.mp p
  cases h
  exact w.property

def fetch (m : BootByteWalk.Bytes) (pc : Nat) := decode (ServiceLoader.block m pc 12)

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
