import FormLang.Architecture.ServiceResidentAnswerDecode
import FormLang.Architecture.ServiceResidentAnswerAttach
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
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

theorem at_11e80a {m} (t : Text m) : fetch m 0x11e80a = some (.scale, 7) := by
  project_linkedSite t.common

theorem at_11e811 {m} (t : Text m) : fetch m 0x11e811 = some (.tag, 7) := by
  project_linkedSite t.common

theorem at_11e818 {m} (t : Text m) : fetch m 0x11e818 = some (.limit, 7) := by
  project_linkedSite t.common

theorem at_11e81f {m} (t : Text m) : fetch m 0x11e81f = some (.cursor, 6) := by
  project_linkedSite t.common

theorem at_11e825 {m} (t : Text m) : fetch m 0x11e825 = some (.nop, 11) := by
  project_linkedSite t.common

theorem at_11e830 {m} (t : Text m) : fetch m 0x11e830 = some (.left, 3) := by
  project_linkedSite t.common

theorem at_11e833 {m} (t : Text m) : fetch m 0x11e833 = some (.add, 4) := by
  project_linkedSite t.common

theorem at_11e837 {m} (t : Text m) : fetch m 0x11e837 = some (.right, 4) := by
  project_linkedSite t.common

theorem at_11e83b {m} (t : Text m) : fetch m 0x11e83b = some (.cmp, 3) := by
  project_linkedSite t.common

theorem at_11e83e {m} (t : Text m) : fetch m 0x11e83e = some (.again, 2) := by
  project_linkedSite t.common

theorem at_11e840 {m} (t : Text m) : fetch m 0x11e840 = some (.serial, 8) := by
  project_linkedSite t.common

theorem at_11ea01 {m} (t : Text m) : fetch m 0x11ea01 = some (.ax, 3) := by
  project_linkedSite t.check

theorem at_11ea04 {m} (t : Text m) : fetch m 0x11ea04 = some (.result, 2) := by
  project_linkedSite t.check

theorem at_11ea06 {m} (t : Text m) : fetch m 0x11ea06 = some (.dx, 3) := by
  project_linkedSite t.check

theorem at_11ea09 {m} (t : Text m) : fetch m 0x11ea09 = some (.badDX, 6) := by
  project_linkedSite t.check

theorem at_11ea0f {m} (t : Text m) : fetch m 0x11ea0f = some (.invalid, 5) := by
  project_linkedSite t.check

theorem at_11ea14 {m} (t : Text m) : fetch m 0x11ea14 = some (.joinInvalid, 5) := by
  project_linkedSite t.check

theorem at_11ea5e {m} (t : Text m) : fetch m 0x11ea5e = some (.dec, 4) := by
  project_linkedSite t.value

theorem at_11ea62 {m} (t : Text m) : fetch m 0x11ea62 = some (.badAX, 6) := by
  project_linkedSite t.value

theorem at_11ea68 {m} (t : Text m) : fetch m 0x11ea68 = some (.bound, 7) := by
  project_linkedSite t.value

theorem at_11ea6f {m} (t : Text m) : fetch m 0x11ea6f = some (.large, 6) := by
  project_linkedSite t.value

theorem at_11ea75 {m} (t : Text m) : fetch m 0x11ea75 = some (.copy, 3) := by
  project_linkedSite t.value

theorem at_11ea78 {m} (t : Text m) : fetch m 0x11ea78 = some (.ok, 5) := by
  project_linkedSite t.value

theorem at_11ea7d {m} (t : Text m) : fetch m 0x11ea7d = some (.joinResult, 5) := by
  project_linkedSite t.value

#print axioms at_11e80a
#print axioms at_11e811
#print axioms at_11e818
#print axioms at_11e81f
#print axioms at_11e825
#print axioms at_11e830
#print axioms at_11e833
#print axioms at_11e837
#print axioms at_11e83b
#print axioms at_11e83e
#print axioms at_11e840
#print axioms at_11ea01
#print axioms at_11ea04
#print axioms at_11ea06
#print axioms at_11ea09
#print axioms at_11ea0f
#print axioms at_11ea14
#print axioms at_11ea5e
#print axioms at_11ea62
#print axioms at_11ea68
#print axioms at_11ea6f
#print axioms at_11ea75
#print axioms at_11ea78
#print axioms at_11ea7d

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
