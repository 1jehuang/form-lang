import FormLang.Architecture.ServiceResidentMaskDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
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


theorem at_11e428 {m} (t : Text m) : fetch m 0x11e428 = some (.status, 2) := by
  project_site t.poll

theorem at_11e42a {m} (t : Text m) : fetch m 0x11e42a = some (.input, 1) := by
  project_site t.poll

theorem at_11e42b {m} (t : Text m) : fetch m 0x11e42b = some (.testError, 2) := by
  project_site t.poll

theorem at_11e42d {m} (t : Text m) : fetch m 0x11e42d = some (.jne false 92, 2) := by
  project_site t.poll

theorem at_11e42f {m} (t : Text m) : fetch m 0x11e42f = some (.testRx, 2) := by
  project_site t.poll

theorem at_11e431 {m} (t : Text m) : fetch m 0x11e431 = some (.jne false 92, 2) := by
  project_site t.poll

theorem at_11e433 {m} (t : Text m) : fetch m 0x11e433 = some (.limit, 5) := by
  project_site t.poll

theorem at_11e438 {m} (t : Text m) : fetch m 0x11e438 = some (.phase, 2) := by
  project_site t.poll

theorem at_11e43a {m} (t : Text m) : fetch m 0x11e43a = some (.je false 15, 2) := by
  project_site t.poll

theorem at_11e43c {m} (t : Text m) : fetch m 0x11e43c = some (.jmp false 65, 2) := by
  project_site t.poll

theorem at_11e43e {m} (t : Text m) : fetch m 0x11e43e = some (.nop, 2) := by
  project_site t.poll

theorem at_11e440 {m} (t : Text m) : fetch m 0x11e440 = some (.status, 2) := by
  project_site t.poll

theorem at_11e442 {m} (t : Text m) : fetch m 0x11e442 = some (.input, 1) := by
  project_site t.poll

theorem at_11e443 {m} (t : Text m) : fetch m 0x11e443 = some (.testError, 2) := by
  project_site t.poll

theorem at_11e445 {m} (t : Text m) : fetch m 0x11e445 = some (.jne false 9, 2) := by
  project_site t.poll

theorem at_11e447 {m} (t : Text m) : fetch m 0x11e447 = some (.testRx, 2) := by
  project_site t.poll

theorem at_11e449 {m} (t : Text m) : fetch m 0x11e449 = some (.jne false 68, 2) := by
  project_site t.poll

theorem at_11e44b {m} (t : Text m) : fetch m 0x11e44b = some (.dec, 3) := by
  project_site t.poll

theorem at_11e44e {m} (t : Text m) : fetch m 0x11e44e = some (.jne true 16, 2) := by
  project_site t.poll

theorem at_11e450 {m} (t : Text m) : fetch m 0x11e450 = some (.pop3, 5) := by
  project_site t.exit

theorem at_11e455 {m} (t : Text m) : fetch m 0x11e455 = some (.pop5, 5) := by
  project_site t.exit

theorem at_11e45a {m} (t : Text m) : fetch m 0x11e45a = some (.result, 2) := by
  project_site t.exit

theorem at_11e45c {m} (t : Text m) : fetch m 0x11e45c = some (.pop12, 5) := by
  project_site t.exit

theorem at_11e461 {m} (t : Text m) : fetch m 0x11e461 = some (.pop13, 5) := by
  project_site t.exit

theorem at_11e466 {m} (t : Text m) : fetch m 0x11e466 = some (.pop14, 5) := by
  project_site t.exit

theorem at_11e46b {m} (t : Text m) : fetch m 0x11e46b = some (.pop15, 8) := by
  project_site t.exit

theorem at_11e473 {m} (t : Text m) : fetch m 0x11e473 = some (.release, 7) := by
  project_site t.exit

theorem at_11e47a {m} (t : Text m) : fetch m 0x11e47a = some (.ret, 1) := by
  project_site t.exit

theorem at_11e47b {m} (t : Text m) : fetch m 0x11e47b = some (.testRx, 2) := by
  project_site t.read

theorem at_11e47d {m} (t : Text m) : fetch m 0x11e47d = some (.jne false 16, 2) := by
  project_site t.read

theorem at_11e47f {m} (t : Text m) : fetch m 0x11e47f = some (.call true (0x11e484 - 0x1005f9), 5) := by
  project_site t.read

theorem at_11e484 {m} (t : Text m) : fetch m 0x11e484 = some (.status, 2) := by
  project_site t.read

theorem at_11e486 {m} (t : Text m) : fetch m 0x11e486 = some (.input, 1) := by
  project_site t.read

theorem at_11e487 {m} (t : Text m) : fetch m 0x11e487 = some (.testError, 2) := by
  project_site t.read

theorem at_11e489 {m} (t : Text m) : fetch m 0x11e489 = some (.je true 16, 2) := by
  project_site t.read

theorem at_11e48b {m} (t : Text m) : fetch m 0x11e48b = some (.clear, 2) := by
  project_site t.read

theorem at_11e48d {m} (t : Text m) : fetch m 0x11e48d = some (.jmp true 63, 2) := by
  project_site t.read

theorem at_11e48f {m} (t : Text m) : fetch m 0x11e48f = some (.bump, 4) := by
  project_site t.read

theorem at_11e493 {m} (t : Text m) : fetch m 0x11e493 = some (.data, 3) := by
  project_site t.read

theorem at_11e496 {m} (t : Text m) : fetch m 0x11e496 = some (.input, 1) := by
  project_site t.read

theorem at_11e497 {m} (t : Text m) : fetch m 0x11e497 = some (.store, 3) := by
  project_site t.read

theorem at_11e49a {m} (t : Text m) : fetch m 0x11e49a = some (.endPtr, 5) := by
  project_site t.read

theorem at_11e49f {m} (t : Text m) : fetch m 0x11e49f = some (.clear, 2) := by
  project_site t.read

theorem at_11e4a1 {m} (t : Text m) : fetch m 0x11e4a1 = some (.cmp, 3) := by
  project_site t.read

theorem at_11e4a4 {m} (t : Text m) : fetch m 0x11e4a4 = some (.jne true 126, 2) := by
  project_site t.read

theorem at_11e4a6 {m} (t : Text m) : fetch m 0x11e4a6 = some (.load, 5) := by
  project_site t.guard

theorem at_11e4ab {m} (t : Text m) : fetch m 0x11e4ab = some (.copy, 3) := by
  project_site t.guard

theorem at_11e4ae {m} (t : Text m) : fetch m 0x11e4ae = some (.invert, 2) := by
  project_site t.guard

theorem at_11e4b0 {m} (t : Text m) : fetch m 0x11e4b0 = some (.pin, 3) := by
  project_site t.guard

theorem at_11e4b3 {m} (t : Text m) : fetch m 0x11e4b3 = some (.subset, 2) := by
  project_site t.guard

theorem at_11e4b5 {m} (t : Text m) : fetch m 0x11e4b5 = some (.jne true 44, 2) := by
  project_site t.guard

theorem at_11e4b7 {m} (t : Text m) : fetch m 0x11e4b7 = some (.testMask, 3) := by
  project_site t.guard

theorem at_11e4ba {m} (t : Text m) : fetch m 0x11e4ba = some (.je false 1225, 6) := by
  project_site t.guard

#print axioms at_11e428
#print axioms at_11e42a
#print axioms at_11e42b
#print axioms at_11e42d
#print axioms at_11e42f
#print axioms at_11e431
#print axioms at_11e433
#print axioms at_11e438
#print axioms at_11e43a
#print axioms at_11e43c
#print axioms at_11e43e
#print axioms at_11e440
#print axioms at_11e442
#print axioms at_11e443
#print axioms at_11e445
#print axioms at_11e447
#print axioms at_11e449
#print axioms at_11e44b
#print axioms at_11e44e
#print axioms at_11e450
#print axioms at_11e455
#print axioms at_11e45a
#print axioms at_11e45c
#print axioms at_11e461
#print axioms at_11e466
#print axioms at_11e46b
#print axioms at_11e473
#print axioms at_11e47a
#print axioms at_11e47b
#print axioms at_11e47d
#print axioms at_11e47f
#print axioms at_11e484
#print axioms at_11e486
#print axioms at_11e487
#print axioms at_11e489
#print axioms at_11e48b
#print axioms at_11e48d
#print axioms at_11e48f
#print axioms at_11e493
#print axioms at_11e496
#print axioms at_11e497
#print axioms at_11e49a
#print axioms at_11e49f
#print axioms at_11e4a1
#print axioms at_11e4a4
#print axioms at_11e4a6
#print axioms at_11e4ab
#print axioms at_11e4ae
#print axioms at_11e4b0
#print axioms at_11e4b3
#print axioms at_11e4b5
#print axioms at_11e4b7
#print axioms at_11e4ba

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
