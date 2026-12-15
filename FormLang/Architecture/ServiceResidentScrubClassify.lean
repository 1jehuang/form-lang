import FormLang.Architecture.ServiceResidentScrubCheck

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

def Miss (rd : Reader) (ws : List Nat) (s : Span) (i : Nat) : Prop :=
  i < s.count ∧ (∀ j, j < i → rd ws (s.base + 8*j) = some 0) ∧
    rd ws (s.base + 8*i) ≠ some 0

theorem classify (rd : Reader) (ws : List Nat) (s : Span) :
    Matches rd ws s ∨ ∃ i, Miss rd ws s i := by
  obtain ⟨a,n⟩ := s
  induction n with
  | zero => simp [Matches, Span.visits]
  | succ n ih =>
    rcases ih with ok | ⟨i, hi, pre, bad⟩
    · by_cases last : rd ws (a + 8*n) = some 0
      · left
        simp only [Matches, Span.visits, List.range_succ, List.map_append,
          List.map_singleton, List.mem_append, List.mem_singleton]
        rintro p (hp | rfl)
        · exact ok p hp
        · exact last
      · exact .inr ⟨n, Nat.lt_succ_self n, fun j hj =>
          ok _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), last⟩
    · exact .inr ⟨i, Nat.lt_succ_of_lt hi, pre, bad⟩

theorem Miss.scan_eq {rd ws s i} (bad : Miss rd ws s i) (rest : List Nat) :
    scan (rd ws) (s.visits ++ rest) =
      ⟨(rd ws (s.base + 8*i)).map (fun _ => false), i+1⟩ := by
  have split : s.count = i+1 + (s.count - (i+1)) := (Nat.add_sub_of_le bad.1).symm
  rw [Span.visits, split, List.range_add, List.range_succ]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  have ok : ∀ p ∈ (List.range i).map (fun j => s.base + 8*j), rd ws p = some 0 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact bad.2.1 j (List.mem_range.mp hj)
  simpa only [List.length_map, List.length_range] using
    scan_first_bad (rd ws) _ _ _ ok bad.2.2

#print axioms classify
#print axioms Miss.scan_eq
end FormLang.Architecture.ServiceResidentWipe.Scrub
