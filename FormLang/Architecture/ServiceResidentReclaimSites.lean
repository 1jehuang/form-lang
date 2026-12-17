import FormLang.Architecture.ServiceResidentReclaimDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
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

theorem at_11e713 {m} (t : Text m) : fetch m 0x11e713 = some (.pointer, 5) := by
  project_linkedSite t.caller

theorem at_11e718 {m} (t : Text m) : fetch m 0x11e718 = some (.count, 5) := by
  project_linkedSite t.caller

theorem at_11e71d {m} (t : Text m) : fetch m 0x11e71d = some (.saveAX, 5) := by
  project_linkedSite t.caller

theorem at_11e722 {m} (t : Text m) : fetch m 0x11e722 = some (.saveDX, 5) := by
  project_linkedSite t.caller

theorem at_11e727 {m} (t : Text m) : fetch m 0x11e727 = some (.call, 5) := by
  project_linkedSite t.caller

theorem at_11e72c {m} (t : Text m) : fetch m 0x11e72c = some (.mode, 6) := by
  project_linkedSite t.caller

theorem at_11e732 {m} (t : Text m) : fetch m 0x11e732 = some (.index, 5) := by
  project_linkedSite t.caller

theorem at_11e737 {m} (t : Text m) : fetch m 0x11e737 = some (.ax, 5) := by
  project_linkedSite t.caller

theorem at_11e73c {m} (t : Text m) : fetch m 0x11e73c = some (.dx, 5) := by
  project_linkedSite t.caller

theorem at_11e741 {m} (t : Text m) : fetch m 0x11e741 = some (.jump, 2) := by
  project_linkedSite t.caller

theorem at_11e760 {m} (t : Text m) : fetch m 0x11e760 = some (.inc, 4) := by
  project_linkedSite t.loop

theorem at_11e764 {m} (t : Text m) : fetch m 0x11e764 = some (.limit, 7) := by
  project_linkedSite t.loop

theorem at_11e76b {m} (t : Text m) : fetch m 0x11e76b = some (.done, 6) := by
  project_linkedSite t.loop

theorem at_11e771 {m} (t : Text m) : fetch m 0x11e771 = some (.test, 9) := by
  project_linkedSite t.loop

theorem at_11e77a {m} (t : Text m) : fetch m 0x11e77a = some (.back, 2) := by
  project_linkedSite t.loop

theorem at_11e77c {m} (t : Text m) : fetch m 0x11e77c = some (.fail, 3) := by
  project_linkedSite t.loop

theorem at_11e77f {m} (t : Text m) : fetch m 0x11e77f = some (.stop, 5) := by
  project_linkedSite t.loop

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
