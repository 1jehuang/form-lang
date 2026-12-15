import FormLang.Architecture.ServiceResidentScrubText
import FormLang.Architecture.ServiceResidentScrubDecode

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

def fetch (m : Bytes) (pc : Nat) := decode (ServiceLoader.block m pc 12)

private theorem site {m pc a n xs op k} (block : ServiceLoader.block m a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12)
    (fixed : ∀ tail, decode (((xs.drop (pc-a)).take k) ++ tail) = some (op,k)) :
    fetch m pc = some (op,k) := by
  obtain ⟨tail, h⟩ := window block lo hi width
  unfold fetch
  rw [h]
  exact fixed tail

local macro "project_site " b:term : tactic =>
  `(tactic| exact site $b (by decide) (by decide) (by decide) (fun _ => rfl))

theorem at_1003da {m} (t : Text m) : fetch m 0x1003da = some (.cmp 1, 3) := by
  project_site t.route

theorem at_1003dd {m} (t : Text m) : fetch m 0x1003dd = some (.jne 0x246, 6) := by
  project_site t.route

theorem at_1003e3 {m} (t : Text m) : fetch m 0x1003e3 = some (.jmp 0x24b, 5) := by
  project_site t.route

theorem at_100629 {m} (t : Text m) : fetch m 0x100629 = some (.mov 3 0x11, 5) := by
  project_site t.entry

theorem at_10062e {m} (t : Text m) : fetch m 0x10062e = some (.jmp 0x1d9cd, 5) := by
  project_site t.entry

theorem at_100633 {m} (t : Text m) : fetch m 0x100633 = some (.mov 3 0x10, 5) := by
  project_site t.entry

theorem at_100638 {m} (t : Text m) : fetch m 0x100638 = some (.jmp 0x1d9c3, 5) := by
  project_site t.entry

theorem at_11e000 {m} (t : Text m) : fetch m 0x11e000 = some (.cli, 1) := by
  project_site t.wipe

theorem at_11e001 {m} (t : Text m) : fetch m 0x11e001 = some (.cld, 1) := by
  project_site t.wipe

theorem at_11e002 {m} (t : Text m) : fetch m 0x11e002 = some (.zero 0, 2) := by
  project_site t.wipe

theorem at_11e004 {m} (t : Text m) : fetch m 0x11e004 = some (.store 0x101128, 12) := by
  project_site t.wipe

theorem at_11e010 {m} (t : Text m) : fetch m 0x11e010 = some (.store 0x101130, 12) := by
  project_site t.wipe

theorem at_11e01c {m} (t : Text m) : fetch m 0x11e01c = some (.store 0x1010c4, 12) := by
  project_site t.wipe

theorem at_11e028 {m} (t : Text m) : fetch m 0x11e028 = some (.mov 7 0x600000, 5) := by
  project_site t.wipe

theorem at_11e02d {m} (t : Text m) : fetch m 0x11e02d = some (.mov 1 512, 5) := by
  project_site t.wipe

theorem at_11e032 {m} (t : Text m) : fetch m 0x11e032 = some (.stos, 3) := by
  project_site t.wipe

theorem at_11e035 {m} (t : Text m) : fetch m 0x11e035 = some (.mov 7 0x107000, 5) := by
  project_site t.wipe

theorem at_11e03a {m} (t : Text m) : fetch m 0x11e03a = some (.mov 1 3072, 5) := by
  project_site t.wipe

theorem at_11e03f {m} (t : Text m) : fetch m 0x11e03f = some (.stos, 3) := by
  project_site t.wipe

theorem at_11e042 {m} (t : Text m) : fetch m 0x11e042 = some (.mov 7 0x111000, 5) := by
  project_site t.wipe

theorem at_11e047 {m} (t : Text m) : fetch m 0x11e047 = some (.mov 1 6656, 5) := by
  project_site t.wipe

theorem at_11e04c {m} (t : Text m) : fetch m 0x11e04c = some (.stos, 3) := by
  project_site t.wipe

theorem at_11e04f {m} (t : Text m) : fetch m 0x11e04f = some (.mov 7 0x600000, 5) := by
  project_site t.wipe

theorem at_11e054 {m} (t : Text m) : fetch m 0x11e054 = some (.mov 1 512, 5) := by
  project_site t.wipe

theorem at_11e059 {m} (t : Text m) : fetch m 0x11e059 = some (.scas, 3) := by
  project_site t.wipe

theorem at_11e05c {m} (t : Text m) : fetch m 0x11e05c = some (.jne 32, 2) := by
  project_site t.wipe

theorem at_11e05e {m} (t : Text m) : fetch m 0x11e05e = some (.mov 7 0x107000, 5) := by
  project_site t.wipe

theorem at_11e063 {m} (t : Text m) : fetch m 0x11e063 = some (.mov 1 3072, 5) := by
  project_site t.wipe

theorem at_11e068 {m} (t : Text m) : fetch m 0x11e068 = some (.scas, 3) := by
  project_site t.wipe

theorem at_11e06b {m} (t : Text m) : fetch m 0x11e06b = some (.jne 17, 2) := by
  project_site t.wipe

theorem at_11e06d {m} (t : Text m) : fetch m 0x11e06d = some (.mov 7 0x111000, 5) := by
  project_site t.wipe

theorem at_11e072 {m} (t : Text m) : fetch m 0x11e072 = some (.mov 1 6656, 5) := by
  project_site t.wipe

theorem at_11e077 {m} (t : Text m) : fetch m 0x11e077 = some (.scas, 3) := by
  project_site t.wipe

theorem at_11e07a {m} (t : Text m) : fetch m 0x11e07a = some (.jne 2, 2) := by
  project_site t.wipe

theorem at_11e07c {m} (t : Text m) : fetch m 0x11e07c = some (.jmp 5, 2) := by
  project_site t.wipe

theorem at_11e07e {m} (t : Text m) : fetch m 0x11e07e = some (.mov 3 0x12, 5) := by
  project_site t.wipe

theorem at_11e083 {m} (t : Text m) : fetch m 0x11e083 = some (.copy, 2) := by
  project_site t.wipe

theorem at_11e085 {m} (t : Text m) : fetch m 0x11e085 = some (.mov 4 0x11b020, 5) := by
  project_site t.wipe

theorem at_11e08a {m} (t : Text m) : fetch m 0x11e08a = some (.zero 1, 2) := by
  project_site t.wipe

theorem at_11e08c {m} (t : Text m) : fetch m 0x11e08c = some (.zero 2, 2) := by
  project_site t.wipe

theorem at_11e08e {m} (t : Text m) : fetch m 0x11e08e = some (.zero 3, 2) := by
  project_site t.wipe

theorem at_11e090 {m} (t : Text m) : fetch m 0x11e090 = some (.zero 5, 2) := by
  project_site t.wipe

theorem at_11e092 {m} (t : Text m) : fetch m 0x11e092 = some (.zero 6, 2) := by
  project_site t.wipe

theorem at_11e094 {m} (t : Text m) : fetch m 0x11e094 = some (.zero 7, 2) := by
  project_site t.wipe

theorem at_11e096 {m} (t : Text m) : fetch m 0x11e096 = some (.zero 8, 3) := by
  project_site t.wipe

theorem at_11e099 {m} (t : Text m) : fetch m 0x11e099 = some (.zero 9, 3) := by
  project_site t.wipe

theorem at_11e09c {m} (t : Text m) : fetch m 0x11e09c = some (.zero 10, 3) := by
  project_site t.wipe

theorem at_11e09f {m} (t : Text m) : fetch m 0x11e09f = some (.zero 11, 3) := by
  project_site t.wipe

theorem at_11e0a2 {m} (t : Text m) : fetch m 0x11e0a2 = some (.zero 12, 3) := by
  project_site t.wipe

theorem at_11e0a5 {m} (t : Text m) : fetch m 0x11e0a5 = some (.zero 13, 3) := by
  project_site t.wipe

theorem at_11e0a8 {m} (t : Text m) : fetch m 0x11e0a8 = some (.zero 14, 3) := by
  project_site t.wipe

theorem at_11e0ab {m} (t : Text m) : fetch m 0x11e0ab = some (.zero 15, 3) := by
  project_site t.wipe

theorem at_11e0ae {m} (t : Text m) : fetch m 0x11e0ae = some (.out 0xf4, 2) := by
  project_site t.wipe

theorem at_11e0b0 {m} (t : Text m) : fetch m 0x11e0b0 = some (.hlt, 1) := by
  project_site t.wipe

end FormLang.Architecture.ServiceResidentWipe.Scrub
