import FormLang.Architecture.ServiceResidentIssueDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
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

theorem at_11e63a {m} (t : Text m) : fetch m 0x11e63a = some (.saveNine, 5) := by
  project_linkedSite t.reader

theorem at_11e63f {m} (t : Text m) : fetch m 0x11e63f = some (.zeroIndex, 2) := by
  project_linkedSite t.reader

theorem at_11e641 {m} (t : Text m) : fetch m 0x11e641 = some (.keepMode, 3) := by
  project_linkedSite t.reader

theorem at_11e644 {m} (t : Text m) : fetch m 0x11e644 = some (.keepTag, 3) := by
  project_linkedSite t.reader

theorem at_11e647 {m} (t : Text m) : fetch m 0x11e647 = some (.saveOwner, 5) := by
  project_linkedSite t.reader

theorem at_11e64c {m} (t : Text m) : fetch m 0x11e64c = some (.point, 3) := by
  project_linkedSite t.reader

theorem at_11e64f {m} (t : Text m) : fetch m 0x11e64f = some (.reset, 2) := by
  project_linkedSite t.reader

theorem at_11e651 {m} (t : Text m) : fetch m 0x11e651 = some (.load, 4) := by
  project_linkedSite t.reader

theorem at_11e655 {m} (t : Text m) : fetch m 0x11e655 = some (.offset, 7) := by
  project_linkedSite t.reader

theorem at_11e65c {m} (t : Text m) : fetch m 0x11e65c = some (.advance, 4) := by
  project_linkedSite t.reader

theorem at_11e660 {m} (t : Text m) : fetch m 0x11e660 = some (.shift, 3) := by
  project_linkedSite t.reader

theorem at_11e663 {m} (t : Text m) : fetch m 0x11e663 = some (.mergeByte, 3) := by
  project_linkedSite t.reader

theorem at_11e666 {m} (t : Text m) : fetch m 0x11e666 = some (.compare, 4) := by
  project_linkedSite t.reader

theorem at_11e66a {m} (t : Text m) : fetch m 0x11e66a = some (.back 27, 2) := by
  project_linkedSite t.reader

theorem at_11e66c {m} (t : Text m) : fetch m 0x11e66c = some (.ticket, 3) := by
  project_linkedSite t.reader

theorem at_11e66f {m} (t : Text m) : fetch m 0x11e66f = some (.restorePtr, 3) := by
  project_linkedSite t.reader

theorem at_11e672 {m} (t : Text m) : fetch m 0x11e672 = some (.restoreOwner, 5) := by
  project_linkedSite t.reader

theorem at_11e677 {m} (t : Text m) : fetch m 0x11e677 = some (.restoreTag, 3) := by
  project_linkedSite t.reader

theorem at_11e67a {m} (t : Text m) : fetch m 0x11e67a = some (.restoreMode, 3) := by
  project_linkedSite t.reader

theorem at_11e67d {m} (t : Text m) : fetch m 0x11e67d = some (.restoreNine, 5) := by
  project_linkedSite t.reader

theorem at_11e682 {m} (t : Text m) : fetch m 0x11e682 = some (.terminal, 4) := by
  project_linkedSite t.reader

theorem at_11e686 {m} (t : Text m) : fetch m 0x11e686 = some (.je 377, 6) := by
  project_linkedSite t.reader

theorem at_11e68c {m} (t : Text m) : fetch m 0x11e68c = some (.stride, 4) := by
  project_linkedSite t.reader

theorem at_11e690 {m} (t : Text m) : fetch m 0x11e690 = some (.epoch, 7) := by
  project_linkedSite t.reader

theorem at_11e697 {m} (t : Text m) : fetch m 0x11e697 = some (.jne 360, 6) := by
  project_linkedSite t.reader

theorem at_11e69d {m} (t : Text m) : fetch m 0x11e69d = some (.mode, 3) := by
  project_linkedSite t.reader

theorem at_11e6a0 {m} (t : Text m) : fetch m 0x11e6a0 = some (.jne 1195, 6) := by
  project_linkedSite t.reader

theorem at_11e6a6 {m} (t : Text m) : fetch m 0x11e6a6 = some (.fuel, 7) := by
  project_linkedSite t.reader

theorem at_11e6ad {m} (t : Text m) : fetch m 0x11e6ad = some (.length, 3) := by
  project_linkedSite t.reader

theorem at_11e6b0 {m} (t : Text m) : fetch m 0x11e6b0 = some (.jb 770, 6) := by
  project_linkedSite t.reader

theorem at_11e6b6 {m} (t : Text m) : fetch m 0x11e6b6 = some (.inc, 4) := by
  project_linkedSite t.reader

theorem at_11e6ba {m} (t : Text m) : fetch m 0x11e6ba = some (.sub, 3) := by
  project_linkedSite t.reader

theorem at_11e6bd {m} (t : Text m) : fetch m 0x11e6bd = some (.putEpoch, 7) := by
  project_linkedSite t.reader

theorem at_11e6c4 {m} (t : Text m) : fetch m 0x11e6c4 = some (.putFuel, 7) := by
  project_linkedSite t.reader

theorem at_11e805 {m} (t : Text m) : fetch m 0x11e805 = some (.clearStatus, 2) := by
  project_linkedSite t.reject

theorem at_11e807 {m} (t : Text m) : fetch m 0x11e807 = some (.clearMode, 3) := by
  project_linkedSite t.reject

theorem at_11e9b8 {m} (t : Text m) : fetch m 0x11e9b8 = some (.clearStatus, 2) := by
  project_linkedSite t.low

theorem at_11e9ba {m} (t : Text m) : fetch m 0x11e9ba = some (.jump 437, 5) := by
  project_linkedSite t.low

theorem at_11eb51 {m} (t : Text m) : fetch m 0x11eb51 = some (.inc, 4) := by
  project_linkedSite t.cancel

theorem at_11eb55 {m} (t : Text m) : fetch m 0x11eb55 = some (.clearMode, 3) := by
  project_linkedSite t.cancel

theorem at_11eb58 {m} (t : Text m) : fetch m 0x11eb58 = some (.putEpoch, 7) := by
  project_linkedSite t.cancel

theorem at_11eb5f {m} (t : Text m) : fetch m 0x11eb5f = some (.jump 858, 5) := by
  project_linkedSite t.cancel

#print axioms at_11e63a
#print axioms at_11e63f
#print axioms at_11e641
#print axioms at_11e644
#print axioms at_11e647
#print axioms at_11e64c
#print axioms at_11e64f
#print axioms at_11e651
#print axioms at_11e655
#print axioms at_11e65c
#print axioms at_11e660
#print axioms at_11e663
#print axioms at_11e666
#print axioms at_11e66a
#print axioms at_11e66c
#print axioms at_11e66f
#print axioms at_11e672
#print axioms at_11e677
#print axioms at_11e67a
#print axioms at_11e67d
#print axioms at_11e682
#print axioms at_11e686
#print axioms at_11e68c
#print axioms at_11e690
#print axioms at_11e697
#print axioms at_11e69d
#print axioms at_11e6a0
#print axioms at_11e6a6
#print axioms at_11e6ad
#print axioms at_11e6b0
#print axioms at_11e6b6
#print axioms at_11e6ba
#print axioms at_11e6bd
#print axioms at_11e6c4
#print axioms at_11e805
#print axioms at_11e807
#print axioms at_11e9b8
#print axioms at_11e9ba
#print axioms at_11eb51
#print axioms at_11eb55
#print axioms at_11eb58
#print axioms at_11eb5f

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
