import FormLang.Architecture.ServiceResidentScrubCheck

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

private theorem split_visits (a i k : Nat) :
    (Span.mk a (i+k)).visits = (Span.mk a i).visits ++ (Span.mk (a+8*i) k).visits := by
  induction i generalizing a with
  | zero => simp [Span.visits]
  | succ i ih =>
    rw [Nat.succ_add, visits_succ, visits_succ a i, List.cons_append, ih,
      show a+8+8*i = a+8*i.succ by omega]

theorem span_prefix {b : ByteArray} {pre rest : List Nat} {a n i : Nat}
    (order : reads b = pre ++ (Span.mk a n).visits ++ rest) (le : i ≤ n) :
    ∃ xs, (reads b).reverse = xs ++ spanRev a i pre.reverse := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨rest.reverse ++ (Span.mk (a+8*i) k).visits.reverse, ?_⟩
  rw [order, split_visits]
  simp only [spanRev, List.reverse_append, List.append_assoc]

theorem span_at {b : ByteArray} {pre rest : List Nat} {a n i : Nat}
    (order : reads b = pre ++ (Span.mk a n).visits ++ rest) (lt : i < n) :
    (reads b)[pre.length+i]? = some (a+8*i) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le lt
  have len : (Span.mk a i).visits.length = i := by simp [Span.visits]
  rw [order, show n = i + (k+1) by omega, split_visits, visits_succ,
    ← List.append_assoc pre, List.append_assoc (pre ++ _), List.getElem?_append_right (by simp [len])]
  simp [len]

end FormLang.Architecture.ServiceResidentWipe.Scrub
