import FormLang.Architecture.ServiceResidentRosterDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

def Boot.rename (b : Boot) (f : Nat → Nat) : Boot :=
  { b with seats := b.seats.map fun s => (s.1, f s.2) }

theorem Boot.renamed_index (b : Boot) {f : Nat → Nat}
    (inj : ∀ x y, f x = f y → x = y) (p : Nat) :
    (b.rename f).index (f p) = b.index p := by
  have eq (x y : Nat) : f x = f y ↔ x = y := ⟨inj x y, congrArg f⟩
  simp only [Boot.index, Boot.rename]
  induction b.seats with
  | nil => rfl
  | cons s tail ih =>
    simp only [List.map_cons, Prod.swap, List.lookup, BEq.beq, eq, ih]

theorem Boot.renamed_owner (b : Boot) (f : Nat → Nat) (i : Nat) :
    (b.rename f).seats.lookup i = (b.seats.lookup i).map f := by
  simp only [Boot.rename]
  induction b.seats with
  | nil => rfl
  | cons s tail ih =>
    simp only [List.map_cons, List.lookup, ih]
    split <;> rfl

#print axioms Boot.renamed_index
#print axioms Boot.renamed_owner
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
