import FormLang.Architecture.ServiceResidentHelloDefs
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

/-- Only the fixed greeting encodings. Bytes after the instruction are ignored. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0xb9::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x10::_ => some (.jump, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x80::0x00::0x00::0x00::0x00::_ => some (.nop, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0xa8::0x20::_ => some (.testReady, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x12::_ => some (.hit, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xe9::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x74::0x0a::_ => some (.empty, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xba::0xfd::0x03::0x00::0x00::_ => some (.statusPort, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xed::_ => some (.clean, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x31::0xc0::_ => some (.zero, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xc3::_ => some (.ret, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x48::0x83::0xc7::0x01::_ => some (.bump, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xba::0xf8::0x03::0x00::0x00::_ => some (.dataPort, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x0f::0xb6::0x47::0xff::_ => some (.load, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xee::_ => some (.write, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x48::0x81::0xff::0xc7::0x07::0x10::0x00::_ => some (.compare, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0xc5::_ => some (.again, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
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

theorem at_11e1e2 {m} (t : Text m) : fetch m 0x11e1e2 = some (.limit, 5) := by
  project_site t.code

theorem at_11e1e7 {m} (t : Text m) : fetch m 0x11e1e7 = some (.jump, 2) := by
  project_site t.code

theorem at_11e1e9 {m} (t : Text m) : fetch m 0x11e1e9 = some (.nop, 7) := by
  project_site t.code

theorem at_11e1f0 {m} (t : Text m) : fetch m 0x11e1f0 = some (.testReady, 2) := by
  project_site t.code

theorem at_11e1f2 {m} (t : Text m) : fetch m 0x11e1f2 = some (.hit, 2) := by
  project_site t.code

theorem at_11e1f4 {m} (t : Text m) : fetch m 0x11e1f4 = some (.dec, 3) := by
  project_site t.code

theorem at_11e1f7 {m} (t : Text m) : fetch m 0x11e1f7 = some (.empty, 2) := by
  project_site t.code

theorem at_11e1f9 {m} (t : Text m) : fetch m 0x11e1f9 = some (.statusPort, 5) := by
  project_site t.code

theorem at_11e1fe {m} (t : Text m) : fetch m 0x11e1fe = some (.input, 1) := by
  project_site t.code

theorem at_11e1ff {m} (t : Text m) : fetch m 0x11e1ff = some (.testError, 2) := by
  project_site t.code

theorem at_11e201 {m} (t : Text m) : fetch m 0x11e201 = some (.clean, 2) := by
  project_site t.code

theorem at_11e203 {m} (t : Text m) : fetch m 0x11e203 = some (.zero, 2) := by
  project_site t.code

theorem at_11e205 {m} (t : Text m) : fetch m 0x11e205 = some (.ret, 1) := by
  project_site t.code

theorem at_11e206 {m} (t : Text m) : fetch m 0x11e206 = some (.bump, 4) := by
  project_site t.code

theorem at_11e20a {m} (t : Text m) : fetch m 0x11e20a = some (.dataPort, 5) := by
  project_site t.code

theorem at_11e20f {m} (t : Text m) : fetch m 0x11e20f = some (.load, 4) := by
  project_site t.code

theorem at_11e213 {m} (t : Text m) : fetch m 0x11e213 = some (.write, 1) := by
  project_site t.code

theorem at_11e214 {m} (t : Text m) : fetch m 0x11e214 = some (.compare, 7) := by
  project_site t.code

theorem at_11e21b {m} (t : Text m) : fetch m 0x11e21b = some (.again, 2) := by
  project_site t.code

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
