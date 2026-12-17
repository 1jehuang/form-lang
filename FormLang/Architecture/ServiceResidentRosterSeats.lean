import FormLang.Architecture.ServiceResidentRosterDefs
namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

private theorem lookup_seat {xs : List (Nat × Nat)} {i p}
    (unique : (xs.map Prod.fst).Nodup) : xs.lookup i = some p ↔ (i,p) ∈ xs := by
  constructor
  · intro found
    obtain ⟨pre, post, rfl, _⟩ := List.lookup_eq_some_iff.mp found
    simp
  · intro mem
    induction xs with
    | nil => contradiction
    | cons q xs ih =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp mem with rfl | h
      · exact List.lookup_cons_self
      · have ne : i ≠ q.1 := fun eq => fresh (List.mem_map.mpr ⟨(i,p),h,eq⟩)
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
        exact ih rest h

theorem Checked.index_iff {b a z h m n u p i} (c : Checked b a z h m n u) :
    b.index p = some i ↔ (i,p) ∈ b.seats := by
  unfold Boot.index
  rw [lookup_seat]
  · simp [List.mem_map, Prod.swap, and_assoc, and_comm]
  · rw [List.map_map]
    exact c.distinct

theorem Checked.owner_iff {b a z h m n u p i} (c : Checked b a z h m n u) :
    b.seats.lookup i = some p ↔ (i,p) ∈ b.seats := by
  apply lookup_seat
  rw [c.slots]
  exact List.filter_sublist.nodup List.nodup_range

theorem Checked.enabled {b a z h m n u i} (c : Checked b a z h m n u) :
    i ∈ Sys.KResident.owners h.enabled ↔ ∃ p, b.seats.lookup i = some p := by
  rw [← c.slots]
  simp [List.mem_map, c.owner_iff]

#print axioms Checked.index_iff
#print axioms Checked.owner_iff
#print axioms Checked.enabled
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
