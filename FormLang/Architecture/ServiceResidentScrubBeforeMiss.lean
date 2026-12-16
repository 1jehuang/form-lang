import FormLang.Architecture.ServiceResidentScrubClassify

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

theorem before_miss {b : ByteArray} {pre rest : List Nat} {a n i : Nat}
    {rd : Reader} {ws : List Nat}
    (order : reads b = pre ++ (Span.mk a n).visits ++ rest)
    (ok : ∀ p ∈ pre, rd ws p = some 0) (bad : Miss rd ws ⟨a,n⟩ i) :
    ∀ p ∈ (reads b).take (pre.length+i), rd ws p = some 0 := by
  have hi : i ≤ n := Nat.le_of_lt bad.1
  rw [order, List.append_assoc, List.take_append, Nat.add_sub_cancel_left,
    Span.visits, List.take_append_of_le_length (by simpa using hi),
    ← List.map_take, List.take_range, Nat.min_eq_left hi]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ok p (List.mem_of_mem_take hp)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact bad.2.1 j (List.mem_range.mp hj)

/-- Fixed resident instruction projection, not hardware cycles. -/
def offset (j : Nat) : Nat := j + (if j < 512 then 2 else if j < 3584 then 5 else 8)

theorem cost_bound {j : Nat} (hj : j < 10240) : offset j ≤ 10247 := by
  unfold offset
  split
  · omega
  · split <;> omega

#print axioms before_miss
#print axioms cost_bound
end FormLang.Architecture.ServiceResidentWipe.Scrub
