import FormLang.Architecture.ServiceResidentNonceDefs
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

/-- Only the fixed nonce and shared return encodings. Bytes after the instruction are ignored. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0xbf::0x08::0xb4::0x11::0x00::_ => some (.address, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xb9::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x10::_ => some (.jump, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x80::0x00::0x00::0x00::0x00::_ => some (.nop, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0xa8::0x01::_ => some (.testReady, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x11::_ => some (.hit, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xe9::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x74::0xca::_ => some (.empty, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xba::0xfd::0x03::0x00::0x00::_ => some (.statusPort, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xed::_ => some (.clean, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xeb::0xbe::_ => some (.error, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x83::0xc7::0x01::_ => some (.bump, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xba::0xf8::0x03::0x00::0x00::_ => some (.dataPort, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x88::0x47::0xff::_ => some (.store, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x81::0xff::0x10::0xb4::0x11::0x00::_ => some (.compare, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0xc7::_ => some (.again, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x83::0x3d::0xa5::0xd1::0xff::0xff::0x00::_ => some (.inspect, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x74::0x9e::_ => some (.reject, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x31::0xc0::_ => some (.zero, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xc3::_ => some (.ret, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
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

private theorem site {m pc a n xs op k} (block : ServiceLoader.block (Prime.image m) a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12)
    (fixed : ∀ tail, decode (((xs.drop (pc-a)).take k) ++ tail) = some (op,k)) :
    fetch m pc = some (op,k) := by
  obtain ⟨tail, h⟩ := ServiceResidentWipe.Scrub.window block lo hi width
  unfold fetch
  rw [h]
  exact fixed tail

local macro "project_site " b:term : tactic =>
  `(tactic| exact site $b (by decide) (by decide) (by decide) (fun _ => rfl))

theorem at_11e203 {m} (t : Text m) : fetch m 0x11e203 = some (.zero, 2) := by
  project_site t.code

theorem at_11e205 {m} (t : Text m) : fetch m 0x11e205 = some (.ret, 1) := by
  project_site t.code

theorem at_11e21d {m} (t : Text m) : fetch m 0x11e21d = some (.address, 5) := by
  project_site t.body

theorem at_11e222 {m} (t : Text m) : fetch m 0x11e222 = some (.limit, 5) := by
  project_site t.body

theorem at_11e227 {m} (t : Text m) : fetch m 0x11e227 = some (.jump, 2) := by
  project_site t.body

theorem at_11e229 {m} (t : Text m) : fetch m 0x11e229 = some (.nop, 7) := by
  project_site t.body

theorem at_11e230 {m} (t : Text m) : fetch m 0x11e230 = some (.testReady, 2) := by
  project_site t.body

theorem at_11e232 {m} (t : Text m) : fetch m 0x11e232 = some (.hit, 2) := by
  project_site t.body

theorem at_11e234 {m} (t : Text m) : fetch m 0x11e234 = some (.dec, 3) := by
  project_site t.body

theorem at_11e237 {m} (t : Text m) : fetch m 0x11e237 = some (.empty, 2) := by
  project_site t.body

theorem at_11e239 {m} (t : Text m) : fetch m 0x11e239 = some (.statusPort, 5) := by
  project_site t.body

theorem at_11e23e {m} (t : Text m) : fetch m 0x11e23e = some (.input, 1) := by
  project_site t.body

theorem at_11e23f {m} (t : Text m) : fetch m 0x11e23f = some (.testError, 2) := by
  project_site t.body

theorem at_11e241 {m} (t : Text m) : fetch m 0x11e241 = some (.clean, 2) := by
  project_site t.body

theorem at_11e243 {m} (t : Text m) : fetch m 0x11e243 = some (.error, 2) := by
  project_site t.body

theorem at_11e245 {m} (t : Text m) : fetch m 0x11e245 = some (.bump, 4) := by
  project_site t.body

theorem at_11e249 {m} (t : Text m) : fetch m 0x11e249 = some (.dataPort, 5) := by
  project_site t.body

theorem at_11e24e {m} (t : Text m) : fetch m 0x11e24e = some (.input, 1) := by
  project_site t.body

theorem at_11e24f {m} (t : Text m) : fetch m 0x11e24f = some (.store, 3) := by
  project_site t.body

theorem at_11e252 {m} (t : Text m) : fetch m 0x11e252 = some (.compare, 7) := by
  project_site t.body

theorem at_11e259 {m} (t : Text m) : fetch m 0x11e259 = some (.again, 2) := by
  project_site t.body

theorem at_11e25b {m} (t : Text m) : fetch m 0x11e25b = some (.inspect, 8) := by
  project_site t.body

theorem at_11e263 {m} (t : Text m) : fetch m 0x11e263 = some (.reject, 2) := by
  project_site t.body

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
