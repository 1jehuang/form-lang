import FormLang.Architecture.ServiceResidentPacketOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem Each.split {P es ds xs} (a : Each P (es++ds) xs) :
    ∃ us vs, xs = us ++ vs ∧ Each P es us ∧ Each P ds vs := by
  induction es generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, a⟩
  | cons e es ih =>
    cases a with
    | @cons x xs _ _ head tail =>
      obtain ⟨us, vs, rfl, left, right⟩ := ih tail
      exact ⟨x :: us, vs, rfl, .cons head left, right⟩

/-- The index selects the paired state even when the same entry occurs again. -/
theorem Each.atIndex {P es xs e} (a : Each P es xs) {i : Nat} (h : es[i]? = some e) :
    ∃ x, xs[i]? = some x ∧ P x e := by
  induction a generalizing i with
  | nil => cases i <;> cases h
  | cons head _ ih =>
    cases i with
    | zero =>
      change some _ = some e at h
      cases h
      exact ⟨_, rfl, head⟩
    | succ i => exact ih (i := i) h

theorem Each.map {P Q : XSt → Sys.KResident.Entry → Prop} {es xs} (a : Each P es xs)
    (h : ∀ x e, P x e → Q x e) : Each Q es xs := by
  induction a with
  | nil => exact .nil
  | cons head _ ih => exact .cons (h _ _ head) ih

#print axioms Each.split
#print axioms Each.atIndex
#print axioms Each.map

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
