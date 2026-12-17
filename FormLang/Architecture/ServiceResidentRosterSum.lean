import FormLang.Architecture.ServiceResidentRosterDomain
import FormLang.Architecture.ServiceResidentRosterOffers

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

private theorem plus (f g : Nat → Nat) (ps : List Nat) :
    (ps.map (fun p => f p + g p)).sum = (ps.map f).sum + (ps.map g).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem together {e es a z} (ok : step a e = some z)
    (row : Full e es ∨ Cut e es) (cost : Entry → Nat)
    {ps : List Nat} (dis : ps.Nodup) (all : ∀ p ∈ participants e, p ∈ ps) :
    (ps.map fun p => ((select p e es).map cost).sum).sum = (es.map cost).sum := by
  cases e with
  | gap p g =>
    have empty : es = [] := by rcases row with r | r <;> cases r <;> rfl
    subst es
    clear all dis
    induction ps <;> simp_all only [List.map_cons,List.sum_cons,select,List.map_nil,List.sum_nil,Nat.zero_add]
  | boot b =>
    obtain ⟨_,_,_,_,c⟩ := apply_iff.mp ok
    exact c.partitionWith (row.elim c.offered c.covers) dis all cost

private theorem sum {a z log rows} {ps : List Nat} {r : Event → List Entry → Prop}
    (kind : ∀ {e es}, r e es → Full e es ∨ Cut e es) (cost : Entry → Nat)
    (ok : run a log = some z) (s : Shared r log rows)
    (dis : ps.Nodup) (all : ∀ p ∈ log.flatMap participants, p ∈ ps) :
    (ps.map fun p => ((history p log rows).map cost).sum).sum = (rows.flatten.map cost).sum := by
  induction s generalizing a with
  | nil =>
    clear all dis
    change (ps.map fun _ => (0 : Nat)).sum = 0
    induction ps <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.zero_add]
  | @cons e es log rows one rest ih =>
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.flatMap_cons] at all
    have here := together first (kind one) cost dis (fun p h => all p (List.mem_append_left _ h))
    have later := ih more (fun p h => all p (List.mem_append_right _ h))
    simp only [history,List.zipWith_cons_cons,List.flatten_cons,List.map_append,List.sum_append]
    rw [plus,here]
    exact congrArg ((es.map cost).sum + ·) later

/-- Across every slot change, count each publication exactly once,
for the full prediction and independently for any allowed shared cut. -/
theorem Joint.sum {a z log rows} (c : Joint a z log rows) (cost : Entry → Nat) :
    ((principals log).map fun p => ((history p log rows).map cost).sum).sum =
      (rows.flatten.map cost).sum :=
  Roster.sum (fun h => Or.inl h) cost c.checked c.full (distinct log)
    (fun _ h => List.mem_eraseDups.mpr h)

theorem Joint.cut_sum {a z log rows cuts} (c : Joint a z log rows) (o : Shared Cut log cuts)
    (cost : Entry → Nat) :
    ((principals log).map fun p => ((history p log cuts).map cost).sum).sum =
      (cuts.flatten.map cost).sum :=
  Roster.sum (fun h => Or.inr h) cost c.checked o (distinct log)
    (fun _ h => List.mem_eraseDups.mpr h)

#print axioms Joint.sum
#print axioms Joint.cut_sum

end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
