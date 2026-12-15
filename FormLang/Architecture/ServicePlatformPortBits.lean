import FormLang.Architecture.ServicePlatformPortOrder

namespace FormLang.Architecture.ServicePlatformPortOrder
open BootSerialReturn

/-- Count reads and record the read indices immediately preceding writes. -/
private def step (s : Nat × (Nat → Prop)) : Event → Nat × (Nat → Prop)
  | .rd _ => (s.1 + 1, s.2)
  | .wr _ _ => (s.1, fun i => s.2 i ∨ i + 1 = s.1)

private theorem reads (s : Nat × (Nat → Prop)) (k : Nat) :
    (List.replicate k (Event.rd 0x3fd)).foldl step s = (s.1 + k, s.2) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, step] <;> omega

private def observe (es : List Event) := es.foldl step (0, fun _ => False)

private theorem decode {lsr n es} (x : Ordered lsr n es) :
    (observe es).1 = n ∧ ∀ i, (observe es).2 i ↔ i < n ∧ thre (lsr i) := by
  induction x with
  | empty => simp [observe]
  | @next n j v es prior first small ih =>
    obtain ⟨k, rfl, hit, busy⟩ := first
    have diff : n + (k + 1) - n = k + 1 := by omega
    unfold observe at *
    simp only [group, List.foldl_append, reads, diff, List.foldl_cons, List.foldl_nil,
      step, ih.1, ih.2, Nat.add_assoc, true_and]
    intro i
    by_cases h : i < n
    · simp [h, show i < n + (k + 1) by omega, show i + 1 ≠ n + (k + 1) by omega]
    by_cases e : i = n + k
    · subst i
      simp [← Nat.add_assoc, hit]
    have miss : i < n + (k + 1) → ¬ thre (lsr i) := by
      intro lt
      simpa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using busy (i - n) (by omega)
    simp [h, show i + 1 ≠ n + (k + 1) by omega]
    exact miss

theorem recover {lsr other n j es} (x : Ordered lsr n es) (y : Ordered other j es) :
    n = j ∧ ∀ i, i < n → (thre (other i) ↔ thre (lsr i)) := by
  have eq := (decode x).1.symm.trans (decode y).1
  subst j
  refine ⟨rfl, fun i hi => ?_⟩
  simpa [hi] using ((decode y).2 i).symm.trans ((decode x).2 i)

#print axioms recover
end FormLang.Architecture.ServicePlatformPortOrder
