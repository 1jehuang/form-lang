import FormLang.Architecture.ServiceResidentPacketDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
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

theorem at_11e5ad {m} (t : Text m) : fetch m 0x11e5ad = some (.serial, 8) := by
  project_linkedSite t.body

theorem at_11e5b5 {m} (t : Text m) : fetch m 0x11e5b5 = some (.je 449, 6) := by
  project_linkedSite t.body

theorem at_11e5bb {m} (t : Text m) : fetch m 0x11e5bb = some (.owner, 2) := by
  project_linkedSite t.body

theorem at_11e5bd {m} (t : Text m) : fetch m 0x11e5bd = some (.scale, 7) := by
  project_linkedSite t.body

theorem at_11e5c4 {m} (t : Text m) : fetch m 0x11e5c4 = some (.tag, 7) := by
  project_linkedSite t.body

theorem at_11e5cb {m} (t : Text m) : fetch m 0x11e5cb = some (.test, 4) := by
  project_linkedSite t.body

theorem at_11e5cf {m} (t : Text m) : fetch m 0x11e5cf = some (.jne 560, 6) := by
  project_linkedSite t.body

theorem at_11e5d5 {m} (t : Text m) : fetch m 0x11e5d5 = some (.high, 7) := by
  project_linkedSite t.body

theorem at_11e5dc {m} (t : Text m) : fetch m 0x11e5dc = some (.low, 7) := by
  project_linkedSite t.body

theorem at_11e5e3 {m} (t : Text m) : fetch m 0x11e5e3 = some (.shift, 3) := by
  project_linkedSite t.body

theorem at_11e5e6 {m} (t : Text m) : fetch m 0x11e5e6 = some (.add, 2) := by
  project_linkedSite t.body

theorem at_11e5e8 {m} (t : Text m) : fetch m 0x11e5e8 = some (.narrow, 2) := by
  project_linkedSite t.body

theorem at_11e5ea {m} (t : Text m) : fetch m 0x11e5ea = some (.sub, 4) := by
  project_linkedSite t.body

theorem at_11e5ee {m} (t : Text m) : fetch m 0x11e5ee = some (.cap, 6) := by
  project_linkedSite t.body

theorem at_11e5f4 {m} (t : Text m) : fetch m 0x11e5f4 = some (.ja 523, 6) := by
  project_linkedSite t.body

theorem at_11e5fa {m} (t : Text m) : fetch m 0x11e5fa = some (.stride, 7) := by
  project_linkedSite t.body

theorem at_11e601 {m} (t : Text m) : fetch m 0x11e601 = some (.sizeHi, 8) := by
  project_linkedSite t.body

theorem at_11e609 {m} (t : Text m) : fetch m 0x11e609 = some (.pointer, 7) := by
  project_linkedSite t.body

theorem at_11e610 {m} (t : Text m) : fetch m 0x11e610 = some (.sizeLo, 8) := by
  project_linkedSite t.body

theorem at_11e618 {m} (t : Text m) : fetch m 0x11e618 = some (.upper, 3) := by
  project_linkedSite t.body

theorem at_11e61b {m} (t : Text m) : fetch m 0x11e61b = some (.sum, 4) := by
  project_linkedSite t.body

theorem at_11e61f {m} (t : Text m) : fetch m 0x11e61f = some (.save, 3) := by
  project_linkedSite t.body

theorem at_11e622 {m} (t : Text m) : fetch m 0x11e622 = some (.length, 3) := by
  project_linkedSite t.body

theorem at_11e625 {m} (t : Text m) : fetch m 0x11e625 = some (.jne 474, 6) := by
  project_linkedSite t.body

theorem at_11e62b {m} (t : Text m) : fetch m 0x11e62b = some (.readMode, 5) := by
  project_linkedSite t.body

theorem at_11e630 {m} (t : Text m) : fetch m 0x11e630 = some (.mode, 4) := by
  project_linkedSite t.body

theorem at_11e634 {m} (t : Text m) : fetch m 0x11e634 = some (.ja 459, 6) := by
  project_linkedSite t.body

#print axioms at_11e5ad
#print axioms at_11e5b5
#print axioms at_11e5bb
#print axioms at_11e5bd
#print axioms at_11e5c4
#print axioms at_11e5cb
#print axioms at_11e5cf
#print axioms at_11e5d5
#print axioms at_11e5dc
#print axioms at_11e5e3
#print axioms at_11e5e6
#print axioms at_11e5e8
#print axioms at_11e5ea
#print axioms at_11e5ee
#print axioms at_11e5f4
#print axioms at_11e5fa
#print axioms at_11e601
#print axioms at_11e609
#print axioms at_11e610
#print axioms at_11e618
#print axioms at_11e61b
#print axioms at_11e61f
#print axioms at_11e622
#print axioms at_11e625
#print axioms at_11e62b
#print axioms at_11e630
#print axioms at_11e634

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
