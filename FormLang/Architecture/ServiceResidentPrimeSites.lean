import FormLang.Architecture.ServiceResidentPrimeDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

private theorem site {m pc a n xs op k} (block : ServiceLoader.block m a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12)
    (fixed : ∀ tail, decode (((xs.drop (pc-a)).take k) ++ tail) = some (op,k)) :
    fetch m pc = some (op,k) := by
  obtain ⟨tail, h⟩ := ServiceResidentWipe.Scrub.window block lo hi width
  unfold fetch
  rw [h]
  exact fixed tail

local macro "project_site " b:term : tactic =>
  `(tactic| exact site $b (by decide) (by decide) (by decide) (fun _ => rfl))

theorem at_1003d5 {m} (t : Text m) : fetch m 0x1003d5 = some (.call, 5) := by
  project_site t.call

theorem at_11e160 {m} (t : Text m) : fetch m 0x11e160 = some (.base, 5) := by
  project_site t.entry

theorem at_11e165 {m} (t : Text m) : fetch m 0x11e165 = some (.nop, 5) := by
  project_site t.entry

theorem at_11e16a {m} (t : Text m) : fetch m 0x11e16a = some (.nop, 11) := by
  project_site t.entry

theorem at_11e175 {m} (t : Text m) : fetch m 0x11e175 = some (.nop, 11) := by
  project_site t.entry

theorem at_11e180 {m} (t : Text m) : fetch m 0x11e180 = some (.first, 7) := by
  project_site t.entry

theorem at_11e187 {m} (t : Text m) : fetch m 0x11e187 = some (.bump, 4) := by
  project_site t.entry

theorem at_11e18b {m} (t : Text m) : fetch m 0x11e18b = some (.second, 8) := by
  project_site t.entry

theorem at_11e193 {m} (t : Text m) : fetch m 0x11e193 = some (.cmpEnd, 6) := by
  project_site t.entry

theorem at_11e199 {m} (t : Text m) : fetch m 0x11e199 = some (.again, 2) := by
  project_site t.entry

theorem at_11e19b {m} (t : Text m) : fetch m 0x11e19b = some (.cursor, 12) := by
  project_site t.entry

theorem at_11e1a7 {m} (t : Text m) : fetch m 0x11e1a7 = some (.target, 5) := by
  project_site t.entry

theorem at_11e1ac {m} (t : Text m) : fetch m 0x11e1ac = some (.zero, 2) := by
  project_site t.entry

theorem at_11e1ae {m} (t : Text m) : fetch m 0x11e1ae = some (.nop, 7) := by
  project_site t.entry

theorem at_11e1b5 {m} (t : Text m) : fetch m 0x11e1b5 = some (.nop, 11) := by
  project_site t.entry

theorem at_11e1c0 {m} (t : Text m) : fetch m 0x11e1c0 = some (.inc, 3) := by
  project_site t.entry

theorem at_11e1c3 {m} (t : Text m) : fetch m 0x11e1c3 = some (.stride, 4) := by
  project_site t.entry

theorem at_11e1c7 {m} (t : Text m) : fetch m 0x11e1c7 = some (.copy, 2) := by
  project_site t.entry

theorem at_11e1c9 {m} (t : Text m) : fetch m 0x11e1c9 = some (.mask, 3) := by
  project_site t.entry

theorem at_11e1cc {m} (t : Text m) : fetch m 0x11e1cc = some (.lea, 8) := by
  project_site t.entry

theorem at_11e1d4 {m} (t : Text m) : fetch m 0x11e1d4 = some (.store, 4) := by
  project_site t.entry

theorem at_11e1d8 {m} (t : Text m) : fetch m 0x11e1d8 = some (.cmpCount, 3) := by
  project_site t.entry

theorem at_11e1db {m} (t : Text m) : fetch m 0x11e1db = some (.back, 2) := by
  project_site t.entry

theorem at_11e1dd {m} (t : Text m) : fetch m 0x11e1dd = some (.greeting, 5) := by
  project_site t.entry

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
