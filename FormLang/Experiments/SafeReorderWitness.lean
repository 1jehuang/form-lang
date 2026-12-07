import Init

/-!
# Store reordering within one allocation

A memory is one fixed allocation of `n` 32-bit words, indexed in words, not
bytes. Behavior here is the final memory as observed by loads. The intermediate
states need not agree. This sequential model has no concurrency, volatile I/O,
partial-word overlap, pointer provenance rules, or timing observations.
-/
namespace FormLang.Experiments.SafeReorderWitness

abbrev Memory (n : Nat) := Fin n → BitVec 32

def store (m : Memory n) (a : Fin n) (v : BitVec 32) : Memory n :=
  fun q => if q = a then v else m q

/-- Every possible final load agrees, not just the loads at the two targets. -/
theorem distinct_stores_commute (m : Memory n) (a b : Fin n) (h : a ≠ b)
    (x y : BitVec 32) : store (store m a x) b y = store (store m b y) a x := by
  funext q
  by_cases ha : q = a
  · subst q
    simp [store, h]
  · simp [store, ha]

/-- A final load at the shared target distinguishes the two executions. -/
theorem same_address_distinguishes (m : Memory n) (a : Fin n)
    (x y : BitVec 32) (h : x ≠ y) :
    store (store m a x) a y a ≠ store (store m a y) a x a := by
  simpa [store] using Ne.symm h

/-- In either order the intermediate memory still has length `n`. With explicit
bounds for both offsets, a load between stores at the pending target sees its
original value. Distinct words can thus share an allocation without aliasing. -/
theorem intermediate_loads (m : Memory n) (i j : Nat) (hi : i < n) (hj : j < n)
    (hne : i ≠ j) (x y : BitVec 32) :
    store m ⟨i, hi⟩ x ⟨j, hj⟩ = m ⟨j, hj⟩ ∧
    store m ⟨j, hj⟩ y ⟨i, hi⟩ = m ⟨i, hi⟩ := by
  have h : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun e => hne (congrArg Fin.val e)
  simp [store, h, Ne.symm h]

example (m : Memory 2) : store (store m 0 11) 1 22 = store (store m 1 22) 0 11 :=
  distinct_stores_commute m 0 1 (by decide) 11 22

example (m : Memory 2) : store (store m 0 11) 0 22 0 ≠ store (store m 0 22) 0 11 0 :=
  same_address_distinguishes m 0 11 22 (by decide)

end FormLang.Experiments.SafeReorderWitness
