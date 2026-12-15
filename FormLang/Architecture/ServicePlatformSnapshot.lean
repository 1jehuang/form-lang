import FormLang.Architecture.ServicePlatform
import FormLang.Architecture.ServicePlatformBlocks
import FormLang.Architecture.ServicePlatformPages

/-! Read the four staged PT_LOADs back from one post-traffic RAM in file-offset
order. The headers and holes are *not* installed. Every result below holds for
arbitrary padding there. This view is for the existing paired checks, not an ELF
loader, a second boot path, or a claim about the provenance of the firmware. -/
namespace FormLang.Architecture.ServicePlatformSnapshot
open Backend.X64ShippedAccept Backend.X64ShippedPaired BootByteWalk ServicePlatform
open Sys.KBootPages (jobCR3 le)

/-- The two middle segments have the same file bias and meet at 0x18000. -/
def Window (a z : Nat) :=
  (0x1000 ≤ a ∧ z ≤ 0x1db4) ∨ (0x2000 ≤ a ∧ z ≤ 0x18c39) ∨
  (0x19000 ≤ a ∧ z ≤ 0x191c2)

instance (a z) : Decidable (Window a z) := by unfold Window; infer_instance

def physical (a : Nat) :=
  if a < 0x19000 then 0xff000 + a else 0x200000 + (a - 0x19000)

def image (ram pad : Bytes) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 0x191c2 =>
    if Window i.val (i.val+1) then ram (physical i.val) else pad i.val⟩

variable {initial ram : Bytes}

theorem size (ram pad : Bytes) : (image ram pad).size = 0x191c2 := by
  simp only [image, ByteArray.size, Array.size_ofFn]

private theorem index {n : Nat} (f : Fin n → UInt8) (a : Nat) (h : a < n) :
    (ByteArray.mk (Array.ofFn f))[a]?.getD 0 = f ⟨a,h⟩ := by
  have ha : a < (ByteArray.mk (Array.ofFn f)).size := by simpa [ByteArray.size]
  rw [getElem?_pos (ByteArray.mk (Array.ofFn f)) a ha, Option.getD_some,
    ByteArray.getElem_eq_getElem_data]
  exact Array.getElem_ofFn _

theorem read (ram pad : Bytes) (a : Nat) (ha : Window a (a+1)) :
    (image ram pad)[a]?.getD 0 = ram (physical a) := by
  rw [image, index _ a (by unfold Window at ha; omega)]
  exact ite_eq_left ha

theorem loaded (h : Handoff initial ram) (a : Nat) (ha : Window a (a+1)) :
    ram (physical a) = staged[a]?.getD 0 := by
  have eq := ServiceLoader.byte staged_receipt ram (physical a)
  rw [reload h] at eq
  rw [eq]
  unfold physical
  have same {i : Nat} (hi : i = a) : staged[i]?.getD 0 = staged[a]?.getD 0 :=
    congrArg (fun j : Nat => staged[j]?.getD 0) hi
  rcases ha with first | middle | last
  · rw [ite_eq_left (show a < 0x19000 by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact same (by omega)
  · rw [ite_eq_left (show a < 0x19000 by omega), ite_eq_right (by omega)]
    by_cases mid : a < 0x18000
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact same (by omega)
    · rw [ite_eq_left (by omega)]
      exact same (by omega)
  · rw [ite_eq_right (show ¬a < 0x19000 by omega), ite_eq_left (by omega)]
    exact same (by omega)

private def Agree (m b : ByteArray) :=
  ∀ a : Nat, Window a (a+1) → m[a]?.getD 0 = b[a]?.getD 0

private theorem source (h : Handoff initial ram) (pad : Bytes) : Agree (image ram pad) staged :=
  fun a ha => (read ram pad a ha).trans (loaded h a ha)

private theorem extract {m b : ByteArray} (eq : Agree m b)
    (hm : m.size = 0x191c2) (hb : 0x191c2 ≤ b.size)
    (a z : Nat) (ord : a ≤ z) (within : Window a z) : m.extract a z = b.extract a z := by
  unfold Window at within
  rw [show z = a+(z-a) by omega]
  apply (ByteArray.extract_eq_extract_iff_getElem (by omega) (by omega)).mpr
  intro k hk
  have e := eq (a+k) (by unfold Window; omega)
  rw [getElem?_pos m (a+k) (by omega),getElem?_pos b (a+k) (by omega)] at e
  exact e

theorem window (h : Handoff initial ram) (pad : Bytes) (a z : Nat) (ord : a ≤ z)
    (within : Window a z) : (image ram pad).extract a z = staged.extract a z :=
  extract (source h pad) (size ram pad) (by rw [stagedView.size]; decide +kernel) a z ord within

private theorem word_eq {m b : ByteArray} (eq : Agree m b) (n a : Nat)
    (lo : 0x2000 ≤ a) (hi : a+n ≤ 0x18000) : le m a n = le b a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [le,le,eq a (by unfold Window; omega),ih (a+1) (by omega) (by omega)]

/-- Recover the existing paired code, table and token checks on actual RAM,
without requiring an ELF header, a global file oracle or a second load. -/
theorem admitted (h : Handoff initial ram) (pad : Bytes) :
    PairedImage.accept (image ram pad) = true ∧
    ∀ t, jobCR3 (image ram pad) t = jobCR3 staged t := by
  obtain ⟨tables, pair, roots⟩ := ServicePlatformPages.transfer staged_paired
    (m := image ram pad) (by rw [size]; decide) (word_eq (source h pad) 8)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨tables, pair⟩,
    ServicePlatformBlocks.transfer staged_paired (window h pad)⟩, roots⟩

end FormLang.Architecture.ServicePlatformSnapshot
