import FormLang.Sys.KResidentRateHistory

namespace FormLang.Sys.KResident.Review
open KService KServiceSession

abbrev Book := List (Nat × Rate.Snapshot)

def view (m : Book) (i : Nat) : Rate.Snapshot :=
  (m.lookup i).getD ⟨⟨0, 0⟩, none⟩

def write (m : Book) (i : Nat) (u : Rate.Snapshot) : Book :=
  (i, u) :: m.filter (fun p => p.1 != i)

theorem view_self (m : Book) (i : Nat) (u : Rate.Snapshot) : view (write m i u) i = u := by
  simp [view, write]

theorem view_other {i k : Nat} (ne : k ≠ i) (m : Book) (u : Rate.Snapshot) :
    view (write m i u) k = view m k := by
  simp [view, write, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨j, v⟩ := p
    by_cases e : j = i
    · subst j
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr ne] using ih
    · by_cases eq : k = j
      · subst k
        simp [e]
      · simpa [e, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using ih

structure Small (m : Book) : Prop where
  unique : (m.map Prod.fst).Nodup
  bound : ∀ p ∈ m, p.1 < 16

theorem Small.length {m} (h : Small m) : m.length ≤ 16 := by
  have sub : m.map Prod.fst ⊆ List.range 16 := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (h.bound p hp)
  simpa using h.unique.length_le_of_subset sub

theorem Small.write {m i} (h : Small m) (lt : i < 16) (u : Rate.Snapshot) :
    Small (Review.write m i u) := by
  constructor
  · rw [Review.write, List.map_cons, List.nodup_cons]
    refine ⟨?_, h.unique.sublist (List.filter_sublist.map Prod.fst)⟩
    simp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact lt
    · exact h.bound p (List.mem_filter.mp hmem).1

def accounts (m : Book) : Store := m.map (fun p => (p.1, p.2.account))

/-- Both projections use the first matching entry, even for duplicate keys. -/
theorem bank_view (m : Book) (i : Nat) : bank (accounts m) i = (view m i).account := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨j, v⟩ := p
    by_cases eq : i = j
    · simp [bank, accounts, view, eq]
    · simpa [bank, accounts, view, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using ih

end FormLang.Sys.KResident.Review
