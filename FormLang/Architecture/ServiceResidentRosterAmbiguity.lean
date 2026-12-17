import FormLang.Architecture.ServiceResidentRosterCuts
import FormLang.Architecture.ServiceResidentRosterRename
import FormLang.Architecture.ServiceResidentRosterDecode

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)
open ServiceResidentWitnessElf

private def transposeOwner (p q x : Nat) : Nat :=
  if x = p then q else if x = q then p else x

theorem ambiguous {a z : Directory} {b : Boot} {i p q count raw es}
    (ok : b.apply? a = some z) (wire : read? b.seats count raw = some b)
    (cut : Cut (.boot b) es) (seat : b.seats.lookup i = some p)
    (ne : p ≠ q) (same : a p = a q)
    (guess : Directory → Nat → Nat → Bytes → List Entry → Nat) :
    ∃ d t v, d.apply? a = some t ∧ read? d.seats count raw = some d ∧
      Cut (.boot d) es ∧ d.seats.lookup i = some v ∧ v ≠ guess a i count raw es := by
  by_cases hit : p = guess a i count raw es
  · let f := transposeOwner p q
    have inv (x : Nat) : f (f x) = x := by
      by_cases hp : x = p
      · simp [f, transposeOwner, hp, ne.symm]
      by_cases hq : x = q <;> simp [f, transposeOwner, hp, hq, ne.symm]
    have inj (x y : Nat) (h : f x = f y) : x = y := by
      rw [← inv x, h, inv]
    have fixed (x : Nat) : a (f x) = a x := by
      unfold f transposeOwner
      split
      · subst x; exact same.symm
      split
      · subst x; exact same
      · rfl
    obtain ⟨t, valid, _⟩ := rename ok inj fixed
    refine ⟨b.rename f, t, q, valid, (read_iff i).mpr ⟨rfl, ((read_iff i).mp wire).2⟩,
      ?_, ?_, fun h => ne (hit.trans h.symm)⟩
    · cases cut with
      | stop _ empty => exact .stop _ empty
      | live r k => exact Cut.live (b := b.rename f) r k
    · rw [b.renamed_owner, seat]
      simp [f, transposeOwner]
  · exact ⟨b, z, p, ok, wire, cut, seat, hit⟩

#print axioms ambiguous
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
