import FormLang.Architecture.ServiceResidentSubmitDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

private theorem linkedSite {m pc a n xs op k} (block : ServiceLoader.block (Prime.image m) a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12)
    (fixed : ∀ tail, decode (((xs.drop (pc-a)).take k) ++ tail) = some (op,k)) :
    fetch m pc = some (op,k) := by
  obtain ⟨tail, h⟩ := ServiceResidentWipe.Scrub.window block lo hi width
  unfold fetch
  rw [h]
  exact fixed tail

local macro "project_linkedSite " b:term : tactic =>
  `(tactic| exact linkedSite $b (by decide) (by decide) (by decide) (fun _ => rfl))


theorem at_11e4c0 {m} (t : Text m) : fetch m 0x11e4c0 = some (.initPtr, 5) := by
  project_linkedSite t.main

theorem at_11e4c5 {m} (t : Text m) : fetch m 0x11e4c5 = some (.initFlag, 6) := by
  project_linkedSite t.main

theorem at_11e4cb {m} (t : Text m) : fetch m 0x11e4cb = some (.initId, 3) := by
  project_linkedSite t.main

theorem at_11e4ce {m} (t : Text m) : fetch m 0x11e4ce = some (.bit, 4) := by
  project_linkedSite t.main

theorem at_11e4d2 {m} (t : Text m) : fetch m 0x11e4d2 = some (.jae false 85, 2) := by
  project_linkedSite t.main

theorem at_11e4d4 {m} (t : Text m) : fetch m 0x11e4d4 = some (.tag, 4) := by
  project_linkedSite t.main

theorem at_11e4d8 {m} (t : Text m) : fetch m 0x11e4d8 = some (.jne true 142, 6) := by
  project_linkedSite t.main

theorem at_11e4de {m} (t : Text m) : fetch m 0x11e4de = some (.limit, 5) := by
  project_linkedSite t.main

theorem at_11e4e3 {m} (t : Text m) : fetch m 0x11e4e3 = some (.jmp false 20, 2) := by
  project_linkedSite t.main

theorem at_11e4e5 {m} (t : Text m) : fetch m 0x11e4e5 = some (.nop, 3) := by
  project_linkedSite t.main

theorem at_11e4e8 {m} (t : Text m) : fetch m 0x11e4e8 = some (.testRx, 2) := by
  project_linkedSite t.main

theorem at_11e4ea {m} (t : Text m) : fetch m 0x11e4ea = some (.jne false 660, 6) := by
  project_linkedSite t.main

theorem at_11e4f0 {m} (t : Text m) : fetch m 0x11e4f0 = some (.dec, 3) := by
  project_linkedSite t.main

theorem at_11e4f3 {m} (t : Text m) : fetch m 0x11e4f3 = some (.je true 169, 6) := by
  project_linkedSite t.main

theorem at_11e4f9 {m} (t : Text m) : fetch m 0x11e4f9 = some (.status, 2) := by
  project_linkedSite t.main

theorem at_11e4fb {m} (t : Text m) : fetch m 0x11e4fb = some (.input, 1) := by
  project_linkedSite t.main

theorem at_11e4fc {m} (t : Text m) : fetch m 0x11e4fc = some (.testError, 2) := by
  project_linkedSite t.main

theorem at_11e4fe {m} (t : Text m) : fetch m 0x11e4fe = some (.je true 24, 2) := by
  project_linkedSite t.main

theorem at_11e500 {m} (t : Text m) : fetch m 0x11e500 = some (.jmp true 181, 5) := by
  project_linkedSite t.main

theorem at_11e505 {m} (t : Text m) : fetch m 0x11e505 = some (.bump, 4) := by
  project_linkedSite t.main

theorem at_11e509 {m} (t : Text m) : fetch m 0x11e509 = some (.data, 3) := by
  project_linkedSite t.main

theorem at_11e50c {m} (t : Text m) : fetch m 0x11e50c = some (.input, 1) := by
  project_linkedSite t.main

theorem at_11e50d {m} (t : Text m) : fetch m 0x11e50d = some (.payload, 4) := by
  project_linkedSite t.main

theorem at_11e511 {m} (t : Text m) : fetch m 0x11e511 = some (.endPtr, 4) := by
  project_linkedSite t.main

theorem at_11e515 {m} (t : Text m) : fetch m 0x11e515 = some (.donePtr, 3) := by
  project_linkedSite t.main

theorem at_11e518 {m} (t : Text m) : fetch m 0x11e518 = some (.jne false 703, 6) := by
  project_linkedSite t.main

theorem at_11e51e {m} (t : Text m) : fetch m 0x11e51e = some (.publish, 4) := by
  project_linkedSite t.main

theorem at_11e522 {m} (t : Text m) : fetch m 0x11e522 = some (.flag, 7) := by
  project_linkedSite t.main

theorem at_11e529 {m} (t : Text m) : fetch m 0x11e529 = some (.nextId, 4) := by
  project_linkedSite t.main

theorem at_11e52d {m} (t : Text m) : fetch m 0x11e52d = some (.nextFlag, 4) := by
  project_linkedSite t.main

theorem at_11e531 {m} (t : Text m) : fetch m 0x11e531 = some (.nextPtr, 7) := by
  project_linkedSite t.main

theorem at_11e538 {m} (t : Text m) : fetch m 0x11e538 = some (.endId, 4) := by
  project_linkedSite t.main

theorem at_11e53c {m} (t : Text m) : fetch m 0x11e53c = some (.jne true 112, 2) := by
  project_linkedSite t.main

theorem at_11e53e {m} (t : Text m) : fetch m 0x11e53e = some (.save, 3) := by
  project_linkedSite t.main

theorem at_11e541 {m} (t : Text m) : fetch m 0x11e541 = some (.off, 5) := by
  project_linkedSite t.main

theorem at_11e546 {m} (t : Text m) : fetch m 0x11e546 = some (.size, 5) := by
  project_linkedSite t.main

theorem at_11e54b {m} (t : Text m) : fetch m 0x11e54b = some (.call false 1776, 5) := by
  project_linkedSite t.main

theorem at_11e784 {m} (t : Text m) : fetch m 0x11e784 = some (.data, 3) := by
  project_linkedSite t.tail

theorem at_11e787 {m} (t : Text m) : fetch m 0x11e787 = some (.input, 1) := by
  project_linkedSite t.tail

theorem at_11e788 {m} (t : Text m) : fetch m 0x11e788 = some (.limit, 5) := by
  project_linkedSite t.tail

theorem at_11e78d {m} (t : Text m) : fetch m 0x11e78d = some (.low, 3) := by
  project_linkedSite t.tail

theorem at_11e790 {m} (t : Text m) : fetch m 0x11e790 = some (.jmp false 19, 2) := by
  project_linkedSite t.tail

theorem at_11e792 {m} (t : Text m) : fetch m 0x11e792 = some (.nop, 6) := by
  project_linkedSite t.tail

theorem at_11e798 {m} (t : Text m) : fetch m 0x11e798 = some (.testRx, 2) := by
  project_linkedSite t.tail

theorem at_11e79a {m} (t : Text m) : fetch m 0x11e79a = some (.jne false 21, 2) := by
  project_linkedSite t.tail

theorem at_11e79c {m} (t : Text m) : fetch m 0x11e79c = some (.dec, 3) := by
  project_linkedSite t.tail

theorem at_11e79f {m} (t : Text m) : fetch m 0x11e79f = some (.je true 853, 6) := by
  project_linkedSite t.tail

theorem at_11e7a5 {m} (t : Text m) : fetch m 0x11e7a5 = some (.status, 2) := by
  project_linkedSite t.tail

theorem at_11e7a7 {m} (t : Text m) : fetch m 0x11e7a7 = some (.input, 1) := by
  project_linkedSite t.tail

theorem at_11e7a8 {m} (t : Text m) : fetch m 0x11e7a8 = some (.testError, 2) := by
  project_linkedSite t.tail

theorem at_11e7aa {m} (t : Text m) : fetch m 0x11e7aa = some (.je true 20, 2) := by
  project_linkedSite t.tail

theorem at_11e7ac {m} (t : Text m) : fetch m 0x11e7ac = some (.jmp true 865, 5) := by
  project_linkedSite t.tail

theorem at_11e7b1 {m} (t : Text m) : fetch m 0x11e7b1 = some (.data, 3) := by
  project_linkedSite t.tail

theorem at_11e7b4 {m} (t : Text m) : fetch m 0x11e7b4 = some (.input, 1) := by
  project_linkedSite t.tail

theorem at_11e7b5 {m} (t : Text m) : fetch m 0x11e7b5 = some (.high, 3) := by
  project_linkedSite t.tail

theorem at_11e7b8 {m} (t : Text m) : fetch m 0x11e7b8 = some (.reload, 4) := by
  project_linkedSite t.tail

theorem at_11e7bc {m} (t : Text m) : fetch m 0x11e7bc = some (.widen, 3) := by
  project_linkedSite t.tail

theorem at_11e7bf {m} (t : Text m) : fetch m 0x11e7bf = some (.shift, 3) := by
  project_linkedSite t.tail

theorem at_11e7c2 {m} (t : Text m) : fetch m 0x11e7c2 = some (.plus, 2) := by
  project_linkedSite t.tail

theorem at_11e7c4 {m} (t : Text m) : fetch m 0x11e7c4 = some (.compare, 5) := by
  project_linkedSite t.tail

theorem at_11e7c9 {m} (t : Text m) : fetch m 0x11e7c9 = some (.ja true 895, 6) := by
  project_linkedSite t.tail

theorem at_11e7cf {m} (t : Text m) : fetch m 0x11e7cf = some (.zero, 2) := by
  project_linkedSite t.tail

theorem at_11e7d1 {m} (t : Text m) : fetch m 0x11e7d1 = some (.je true 697, 6) := by
  project_linkedSite t.tail

theorem at_11e7d7 {m} (t : Text m) : fetch m 0x11e7d7 = some (.length, 3) := by
  project_linkedSite t.tail

theorem at_11e7da {m} (t : Text m) : fetch m 0x11e7da = some (.first, 3) := by
  project_linkedSite t.tail

theorem at_11e7dd {m} (t : Text m) : fetch m 0x11e7dd = some (.limit, 5) := by
  project_linkedSite t.tail

theorem at_11e7e2 {m} (t : Text m) : fetch m 0x11e7e2 = some (.jmp false 21, 2) := by
  project_linkedSite t.tail

theorem at_11e7e4 {m} (t : Text m) : fetch m 0x11e7e4 = some (.nop, 4) := by
  project_linkedSite t.tail

theorem at_11e7e8 {m} (t : Text m) : fetch m 0x11e7e8 = some (.testRx, 2) := by
  project_linkedSite t.tail

theorem at_11e7ea {m} (t : Text m) : fetch m 0x11e7ea = some (.jne true 747, 6) := by
  project_linkedSite t.tail

theorem at_11e7f0 {m} (t : Text m) : fetch m 0x11e7f0 = some (.dec, 3) := by
  project_linkedSite t.tail

theorem at_11e7f3 {m} (t : Text m) : fetch m 0x11e7f3 = some (.je true 937, 6) := by
  project_linkedSite t.tail

theorem at_11e7f9 {m} (t : Text m) : fetch m 0x11e7f9 = some (.status, 2) := by
  project_linkedSite t.tail

theorem at_11e7fb {m} (t : Text m) : fetch m 0x11e7fb = some (.input, 1) := by
  project_linkedSite t.tail

theorem at_11e7fc {m} (t : Text m) : fetch m 0x11e7fc = some (.testError, 2) := by
  project_linkedSite t.tail

theorem at_11e7fe {m} (t : Text m) : fetch m 0x11e7fe = some (.je true 24, 2) := by
  project_linkedSite t.tail

theorem at_11e800 {m} (t : Text m) : fetch m 0x11e800 = some (.jmp true 949, 5) := by
  project_linkedSite t.tail

#print axioms at_11e4c0
#print axioms at_11e4c5
#print axioms at_11e4cb
#print axioms at_11e4ce
#print axioms at_11e4d2
#print axioms at_11e4d4
#print axioms at_11e4d8
#print axioms at_11e4de
#print axioms at_11e4e3
#print axioms at_11e4e5
#print axioms at_11e4e8
#print axioms at_11e4ea
#print axioms at_11e4f0
#print axioms at_11e4f3
#print axioms at_11e4f9
#print axioms at_11e4fb
#print axioms at_11e4fc
#print axioms at_11e4fe
#print axioms at_11e500
#print axioms at_11e505
#print axioms at_11e509
#print axioms at_11e50c
#print axioms at_11e50d
#print axioms at_11e511
#print axioms at_11e515
#print axioms at_11e518
#print axioms at_11e51e
#print axioms at_11e522
#print axioms at_11e529
#print axioms at_11e52d
#print axioms at_11e531
#print axioms at_11e538
#print axioms at_11e53c
#print axioms at_11e53e
#print axioms at_11e541
#print axioms at_11e546
#print axioms at_11e54b
#print axioms at_11e784
#print axioms at_11e787
#print axioms at_11e788
#print axioms at_11e78d
#print axioms at_11e790
#print axioms at_11e792
#print axioms at_11e798
#print axioms at_11e79a
#print axioms at_11e79c
#print axioms at_11e79f
#print axioms at_11e7a5
#print axioms at_11e7a7
#print axioms at_11e7a8
#print axioms at_11e7aa
#print axioms at_11e7ac
#print axioms at_11e7b1
#print axioms at_11e7b4
#print axioms at_11e7b5
#print axioms at_11e7b8
#print axioms at_11e7bc
#print axioms at_11e7bf
#print axioms at_11e7c2
#print axioms at_11e7c4
#print axioms at_11e7c9
#print axioms at_11e7cf
#print axioms at_11e7d1
#print axioms at_11e7d7
#print axioms at_11e7da
#print axioms at_11e7dd
#print axioms at_11e7e2
#print axioms at_11e7e4
#print axioms at_11e7e8
#print axioms at_11e7ea
#print axioms at_11e7f0
#print axioms at_11e7f3
#print axioms at_11e7f9
#print axioms at_11e7fb
#print axioms at_11e7fc
#print axioms at_11e7fe
#print axioms at_11e800

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
