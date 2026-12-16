import FormLang.Architecture.ServiceResidentGateDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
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


theorem at_11e550 {m} (t : Text m) : fetch m 0x11e550 = some (.found, 4) := by
  project_linkedSite t.body

theorem at_11e554 {m} (t : Text m) : fetch m 0x11e554 = some (.jne 546, 6) := by
  project_linkedSite t.body

theorem at_11e55a {m} (t : Text m) : fetch m 0x11e55a = some (.cursor, 8) := by
  project_linkedSite t.body

theorem at_11e562 {m} (t : Text m) : fetch m 0x11e562 = some (.offset, 4) := by
  project_linkedSite t.body

theorem at_11e566 {m} (t : Text m) : fetch m 0x11e566 = some (.range, 4) := by
  project_linkedSite t.body

theorem at_11e56a {m} (t : Text m) : fetch m 0x11e56a = some (.ja 524, 6) := by
  project_linkedSite t.body

theorem at_11e570 {m} (t : Text m) : fetch m 0x11e570 = some (.copy, 3) := by
  project_linkedSite t.body

theorem at_11e573 {m} (t : Text m) : fetch m 0x11e573 = some (.align, 4) := by
  project_linkedSite t.body

theorem at_11e577 {m} (t : Text m) : fetch m 0x11e577 = some (.jne 511, 6) := by
  project_linkedSite t.body

theorem at_11e57d {m} (t : Text m) : fetch m 0x11e57d = some (.divide, 4) := by
  project_linkedSite t.body

theorem at_11e581 {m} (t : Text m) : fetch m 0x11e581 = some (.mask, 4) := by
  project_linkedSite t.body

theorem at_11e585 {m} (t : Text m) : fetch m 0x11e585 = some (.bit, 3) := by
  project_linkedSite t.body

theorem at_11e588 {m} (t : Text m) : fetch m 0x11e588 = some (.jae 494, 6) := by
  project_linkedSite t.body

theorem at_11e58e {m} (t : Text m) : fetch m 0x11e58e = some (.index, 4) := by
  project_linkedSite t.body

theorem at_11e592 {m} (t : Text m) : fetch m 0x11e592 = some (.flag, 9) := by
  project_linkedSite t.body

theorem at_11e59b {m} (t : Text m) : fetch m 0x11e59b = some (.jne 475, 6) := by
  project_linkedSite t.body

theorem at_11e5a1 {m} (t : Text m) : fetch m 0x11e5a1 = some (.clear, 12) := by
  project_linkedSite t.body

#print axioms at_11e550
#print axioms at_11e554
#print axioms at_11e55a
#print axioms at_11e562
#print axioms at_11e566
#print axioms at_11e56a
#print axioms at_11e570
#print axioms at_11e573
#print axioms at_11e577
#print axioms at_11e57d
#print axioms at_11e581
#print axioms at_11e585
#print axioms at_11e588
#print axioms at_11e58e
#print axioms at_11e592
#print axioms at_11e59b
#print axioms at_11e5a1

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
