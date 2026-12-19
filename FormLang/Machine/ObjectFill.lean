import FormLang.Machine.ObjectPlan

namespace FormLang.Machine.ObjectFill
open Obj ObjectMap ObjectPlan Isa

private theorem step {a : Array Nat} {i x : Nat} {is xs : List Nat}
    (p : Holds a (i :: is) (x :: xs)) :
    Holds (a.setIfInBounds i x) is xs ∧ Filled a [i] (lookup (a.setIfInBounds i x)) := by
  let b := a.setIfInBounds i x
  obtain ⟨lo, hi, empty⟩ := p.left i (by simp)
  obtain ⟨bound, safe, fresh⟩ := p.avail x (by simp)
  have ib : i < a.size := by rw [p.size]; exact hi
  have hit : lookup b i = x := by simp [lookup, b, Array.setIfInBounds, ib]
  have miss {j : Nat} (ne : j ≠ i) : lookup b j = lookup a j := by
    simp [lookup, b, Array.setIfInBounds, ib, Ne.symm ne]
  have same {j : Nat} (ne : j ≠ i) : used (lookup b) j = used (lookup a) j := by
    simp only [used, miss ne]
  have v : Valid (lookup b) := by
    constructor
    · intro j k uj uk eq
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · exact hk.symm
        rw [same hk] at uk
        rw [hit, miss hk] at eq
        exact False.elim (fresh k uk eq.symm)
      rw [same hj] at uj
      by_cases hk : k = i
      · subst k
        rw [miss hj, hit] at eq
        exact False.elim (fresh j uj eq)
      rw [same hk] at uk
      rw [miss hj, miss hk] at eq
      exact p.valid.inj j k uj uk eq
    · intro j uj lt
      have ne : j ≠ i := by omega
      rw [same ne] at uj
      rw [miss ne]
      exact p.valid.abi j uj lt
  have old {j : Nat} (u : used (lookup a) j) : j ≠ i := by
    intro eq
    subst j
    simp [used, empty] at u
  obtain ⟨ni, ids⟩ := List.nodup_cons.mp p.ids
  obtain ⟨nx, regs⟩ := List.nodup_cons.mp p.regs
  change Holds b is xs ∧ Filled a [i] (lookup b)
  refine ⟨⟨by simp [b, p.size], v, ?_, ids, regs, ?_⟩, v, ?_, fun _ u => miss (old u)⟩
  · intro j hj
    have ne : j ≠ i := fun eq => ni (eq ▸ hj)
    rw [miss ne]
    exact p.left j (.tail _ hj)
  · intro y hy
    obtain ⟨l, s, f⟩ := p.avail y (.tail _ hy)
    refine ⟨l, s, ?_⟩
    intro j uj
    by_cases ne : j = i
    · subst j
      rw [hit]
      exact fun eq => nx (eq.symm ▸ hy)
    rw [same ne] at uj
    rw [miss ne]
    exact f j uj
  · intro j hj
    rcases hj with u | mem
    · rw [same (old u)]
      exact u
    obtain rfl := List.mem_singleton.mp mem
    simp [used, hit, hi, bound, safe]

theorem finished {a : Array Nat} {is free : List Nat} {h : Homes}
    (p : Holds a is free) (e : fill a is free = .regs h) : Filled a is h := by
  induction is generalizing a free with
  | nil =>
    rw [fill] at e
    cases e
    exact ⟨p.valid, fun _ u => u.resolve_right (by simp), fun _ _ => rfl⟩
  | cons i is ih =>
    cases free with
    | nil => simp [fill] at e
    | cons x xs =>
      obtain ⟨next, one⟩ := step p
      rw [fill] at e
      have rest := ih next e
      refine ⟨rest.valid, ?_, ?_⟩
      · intro j hj
        apply rest.visible
        rcases hj with u | mem
        · exact .inl (one.visible j (.inl u))
        rcases List.mem_cons.mp mem with eq | tail
        · exact .inl (one.visible j (.inr (by simp [eq])))
        exact .inr tail
      · intro j u
        exact (rest.fixed j (one.visible j (.inl u))).trans (one.fixed j u)

end FormLang.Machine.ObjectFill
