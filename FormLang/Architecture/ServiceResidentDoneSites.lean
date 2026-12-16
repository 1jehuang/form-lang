import FormLang.Architecture.ServiceResidentDoneDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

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


theorem at_11e989 {m} (t : Text m) : fetch m 0x11e989 = some (.banner, 5) := by
  project_site t.banner

theorem at_11e98e {m} (t : Text m) : fetch m 0x11e98e = some (.limit, 5) := by
  project_site t.banner

theorem at_11e993 {m} (t : Text m) : fetch m 0x11e993 = some (.jmp false 20, 2) := by
  project_site t.banner

theorem at_11e995 {m} (t : Text m) : fetch m 0x11e995 = some (.nop, 3) := by
  project_site t.banner

theorem at_11e998 {m} (t : Text m) : fetch m 0x11e998 = some (.testTx, 2) := by
  project_site t.banner

theorem at_11e99a {m} (t : Text m) : fetch m 0x11e99a = some (.jne false 452, 6) := by
  project_site t.banner

theorem at_11e9a0 {m} (t : Text m) : fetch m 0x11e9a0 = some (.dec, 3) := by
  project_site t.banner

theorem at_11e9a3 {m} (t : Text m) : fetch m 0x11e9a3 = some (.je true 1369, 6) := by
  project_site t.banner

theorem at_11e9a9 {m} (t : Text m) : fetch m 0x11e9a9 = some (.status, 5) := by
  project_site t.banner

theorem at_11e9ae {m} (t : Text m) : fetch m 0x11e9ae = some (.input, 1) := by
  project_site t.banner

theorem at_11e9af {m} (t : Text m) : fetch m 0x11e9af = some (.testError, 2) := by
  project_site t.banner

theorem at_11e9b1 {m} (t : Text m) : fetch m 0x11e9b1 = some (.je true 27, 2) := by
  project_site t.banner

theorem at_11e9b3 {m} (t : Text m) : fetch m 0x11e9b3 = some (.jmp true 1384, 5) := by
  project_site t.banner

theorem at_11eb64 {m} (t : Text m) : fetch m 0x11eb64 = some (.bump, 4) := by
  project_site t.loop

theorem at_11eb68 {m} (t : Text m) : fetch m 0x11eb68 = some (.data, 5) := by
  project_site t.loop

theorem at_11eb6d {m} (t : Text m) : fetch m 0x11eb6d = some (.load, 4) := by
  project_site t.loop

theorem at_11eb71 {m} (t : Text m) : fetch m 0x11eb71 = some (.output, 1) := by
  project_site t.loop

theorem at_11eb72 {m} (t : Text m) : fetch m 0x11eb72 = some (.cmpBanner, 7) := by
  project_site t.loop

theorem at_11eb79 {m} (t : Text m) : fetch m 0x11eb79 = some (.jne true 497, 6) := by
  project_site t.loop

theorem at_11eb7f {m} (t : Text m) : fetch m 0x11eb7f = some (.count, 5) := by
  project_site t.loop

theorem at_11eb84 {m} (t : Text m) : fetch m 0x11eb84 = some (.limit, 5) := by
  project_site t.loop

theorem at_11eb89 {m} (t : Text m) : fetch m 0x11eb89 = some (.jmp false 18, 2) := by
  project_site t.loop

theorem at_11eb8b {m} (t : Text m) : fetch m 0x11eb8b = some (.nop, 5) := by
  project_site t.loop

theorem at_11eb90 {m} (t : Text m) : fetch m 0x11eb90 = some (.testTx, 2) := by
  project_site t.loop

theorem at_11eb92 {m} (t : Text m) : fetch m 0x11eb92 = some (.jne false 96, 2) := by
  project_site t.loop

theorem at_11eb94 {m} (t : Text m) : fetch m 0x11eb94 = some (.dec, 3) := by
  project_site t.loop

theorem at_11eb97 {m} (t : Text m) : fetch m 0x11eb97 = some (.je true 1869, 6) := by
  project_site t.loop

theorem at_11eb9d {m} (t : Text m) : fetch m 0x11eb9d = some (.status, 5) := by
  project_site t.loop

theorem at_11eba2 {m} (t : Text m) : fetch m 0x11eba2 = some (.input, 1) := by
  project_site t.loop

theorem at_11eba3 {m} (t : Text m) : fetch m 0x11eba3 = some (.testError, 2) := by
  project_site t.loop

theorem at_11eba5 {m} (t : Text m) : fetch m 0x11eba5 = some (.je true 23, 2) := by
  project_site t.loop

theorem at_11eba7 {m} (t : Text m) : fetch m 0x11eba7 = some (.jmp true 1884, 5) := by
  project_site t.loop

theorem at_11ebf4 {m} (t : Text m) : fetch m 0x11ebf4 = some (.bump, 4) := by
  project_site t.finish

theorem at_11ebf8 {m} (t : Text m) : fetch m 0x11ebf8 = some (.data, 5) := by
  project_site t.finish

theorem at_11ebfd {m} (t : Text m) : fetch m 0x11ebfd = some (.load, 4) := by
  project_site t.finish

theorem at_11ec01 {m} (t : Text m) : fetch m 0x11ec01 = some (.output, 1) := by
  project_site t.finish

theorem at_11ec02 {m} (t : Text m) : fetch m 0x11ec02 = some (.cmpCount, 7) := by
  project_site t.finish

theorem at_11ec09 {m} (t : Text m) : fetch m 0x11ec09 = some (.jne true 139, 6) := by
  project_site t.finish

theorem at_11ec0f {m} (t : Text m) : fetch m 0x11ec0f = some (.success, 5) := by
  project_site t.finish

theorem at_11ec14 {m} (t : Text m) : fetch m 0x11ec14 = some (.jmp true 1993, 5) := by
  project_site t.finish

#print axioms at_11e989
#print axioms at_11e98e
#print axioms at_11e993
#print axioms at_11e995
#print axioms at_11e998
#print axioms at_11e99a
#print axioms at_11e9a0
#print axioms at_11e9a3
#print axioms at_11e9a9
#print axioms at_11e9ae
#print axioms at_11e9af
#print axioms at_11e9b1
#print axioms at_11e9b3
#print axioms at_11eb64
#print axioms at_11eb68
#print axioms at_11eb6d
#print axioms at_11eb71
#print axioms at_11eb72
#print axioms at_11eb79
#print axioms at_11eb7f
#print axioms at_11eb84
#print axioms at_11eb89
#print axioms at_11eb8b
#print axioms at_11eb90
#print axioms at_11eb92
#print axioms at_11eb94
#print axioms at_11eb97
#print axioms at_11eb9d
#print axioms at_11eba2
#print axioms at_11eba3
#print axioms at_11eba5
#print axioms at_11eba7
#print axioms at_11ebf4
#print axioms at_11ebf8
#print axioms at_11ebfd
#print axioms at_11ec01
#print axioms at_11ec02
#print axioms at_11ec09
#print axioms at_11ec0f
#print axioms at_11ec14

end FormLang.Architecture.ServiceResidentWitnessElf.Done
