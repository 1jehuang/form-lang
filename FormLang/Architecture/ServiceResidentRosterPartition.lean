import FormLang.Architecture.ServiceResidentRosterCuts
import FormLang.Architecture.ServiceResidentRosterSeats

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

private theorem chargeOnce (ps : List Nat) (p k : Nat) (f g : Nat → Nat)
    (hit : f p = k + g p) (miss : ∀ q, q ≠ p → f q = g q)
    (unique : ps.Nodup) (mem : p ∈ ps) : (ps.map f).sum = k + (ps.map g).sum := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons, List.sum_cons]
    by_cases eq : q = p
    · subst q
      have same : qs.map f = qs.map g := List.map_congr_left fun r hr =>
        miss r (fun e => fresh (e ▸ hr))
      rw [hit, same, Nat.add_assoc]
    · rw [miss q eq, ih rest ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)), Nat.add_left_comm]

#print axioms chargeOnce

/-- Accumulate against any distinct list containing this boot's payers,
so principals can enter and leave the roster across a history. -/
theorem Checked.partitionWith {b a z h m n u} (c : Checked b a z h m n u) {es : List Entry}
    (covered : ∀ e ∈ es, e.frame.owner ∈ Sys.KResident.owners h.enabled)
    {ps : List Nat} (dis : ps.Nodup) (all : ∀ p ∈ b.seats.map Prod.snd, p ∈ ps) (cost : Entry → Nat) :
    (ps.map fun p => ((select p (.boot b) es).map cost).sum).sum = (es.map cost).sum := by
  induction es with
  | nil =>
    have empty (p : Nat) : select p (.boot b) [] = [] := by
      cases idx : b.index p <;> simp [select, idx, owned]
    simp only [empty, List.map_nil, List.sum_nil]
    clear dis all
    induction ps <;> simp_all only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add]
  | cons e es ih =>
    obtain ⟨p, hp⟩ := c.enabled.mp (covered e (by simp))
    have seat := c.owner_iff.mp hp
    rw [List.map_cons, List.sum_cons, ← ih (fun x hx => covered x (List.mem_cons_of_mem _ hx))]
    apply chargeOnce _ p _ _ _ _ _ dis (all p (List.mem_map.mpr ⟨_, seat, rfl⟩))
    · simp [select, c.index_iff.mpr seat, owned]
    · intro q ne
      have other : b.index q ≠ some e.frame.owner := fun eq =>
        ne (Option.some.inj ((c.owner_iff.mpr (c.index_iff.mp eq)).symm.trans hp))
      cases idx : b.index q with
      | none => simp [select, idx]
      | some i =>
        have diff : i ≠ e.frame.owner := fun eq => other (idx.trans (congrArg some eq))
        simp [select, idx, owned, diff]

theorem Checked.partition {b a z h m n u} (c : Checked b a z h m n u) {es : List Entry}
    (covered : ∀ e ∈ es, e.frame.owner ∈ Sys.KResident.owners h.enabled) (cost : Entry → Nat) :
    ((b.seats.map Prod.snd).map fun p => ((select p (.boot b) es).map cost).sum).sum =
      (es.map cost).sum :=
  c.partitionWith covered c.distinct (fun _ h => h) cost

#print axioms Checked.partitionWith
#print axioms Checked.partition
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
