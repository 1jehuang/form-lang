import FormLang.Experiments.MyersUnary

namespace FormLang.MyersReads

open MyersUnary

/-- The two strings have known common length n. The side bit selects the string. -/
abbrev Address (n : Nat) := Bool × Fin n
abbrev Input (n : Nat) := Address n → UInt8

variable {n : Nat}

def target (x : Input n) :=
  distance (List.ofFn fun i => x (false, i)) (List.ofFn fun i => x (true, i))

/-- Deterministic adaptive algorithms with one byte per query and free computation.
A leaf fixes its answer without further access to the input. -/
inductive Tree (n : Nat) where
  | answer (value : Nat)
  | query (addr : Address n) (next : UInt8 → Tree n)

def Tree.run (x : Input n) : Tree n → Nat × List (Address n)
  | .answer v => (v, [])
  | .query a next =>
    let r := (next (x a)).run x
    (r.1, a :: r.2)

def Correct (t : Tree n) := ∀ x, (t.run x).1 = target x

private theorem agree (t : Tree n) (x y : Input n)
    (h : ∀ a ∈ (t.run x).2, x a = y a) : t.run x = t.run y := by
  induction t with
  | answer => rfl
  | query a next ih =>
    simp only [Tree.run, List.mem_cons] at h ⊢
    rw [← h a (Or.inl rfl), ih (x a) (fun b hb => h b (Or.inr hb))]

private theorem zero_iff (xs ys : List UInt8) : distance xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => simp [distance]
  | cons x xs ih =>
    cases ys with
    | nil => simp [distance]
    | cons y ys =>
      rw [distance, List.cons.injEq, ← ih]
      by_cases h : x = y <;> simp [h] <;> omega

private theorem target_zero (x : Input n) : target x = 0 ↔ ∀ i, x (false, i) = x (true, i) := by
  rw [target, zero_iff]
  constructor
  · intro h i
    have e := congrArg (fun l : List UInt8 => l[i.val]?) h
    simpa [List.getElem?_ofFn, i.isLt] using e
  · intro h
    exact congrArg List.ofFn (funext h)

/-- On any identical pair (in particular two constant strings), every address
must be read. Changing just one skipped byte would leave the path unchanged. -/
theorem reads_every (t : Tree n) (ht : Correct t) (x : Input n) (hx : target x = 0)
    (a : Address n) : a ∈ (t.run x).2 := by
  apply Decidable.byContradiction
  intro missed
  let b : UInt8 := if x a = 0 then 1 else 0
  have diff : b ≠ x a := by
    unfold b
    split
    · rename_i h
      rw [h]
      decide
    · exact Ne.symm (by assumption)
  let y : Input n := fun p => if p = a then b else x p
  have same := agree t x y fun p hp => by
    have ne : p ≠ a := by rintro rfl; contradiction
    simp [y, ne]
  have hy : target y = 0 := by rw [← ht, ← same, ht, hx]
  obtain ⟨s, i⟩ := a
  have ex := (target_zero x).mp hx i
  have ey := (target_zero y).mp hy i
  apply diff
  cases s <;> simp [y] at ey ⊢
  · exact ey.trans ex.symm
  · exact ey.symm.trans ex

private def addresses (n : Nat) : List (Address n) :=
  (List.finRange n).map (Prod.mk false) ++ (List.finRange n).map (Prod.mk true)

private theorem size (n : Nat) : (addresses n).length = 2 * n := by
  simp [addresses, Nat.two_mul]

private theorem distinct (n : Nat) : (addresses n).Nodup := by
  have side (s : Bool) : ((List.finRange n).map (Prod.mk s)).Nodup := by
    simp only [List.Nodup, List.pairwise_map, ne_eq, Prod.mk.injEq, true_and]
    exact List.nodup_finRange n
  rw [addresses, List.nodup_append]
  refine ⟨side _, side _, ?_⟩
  simp

theorem lower_bound (t : Tree n) (ht : Correct t) (x : Input n) (hx : target x = 0) :
    2 * n ≤ (t.run x).2.length := by
  rw [← size]
  exact (distinct n).length_le_of_subset fun a _ => reads_every t ht x hx a

private def scan : List (Address n) → Input n → Tree n
  | [], saved => .answer (target saved)
  | a :: rest, saved => .query a fun v => scan rest fun p => if p = a then v else saved p

private theorem scan_run (ps : List (Address n)) (saved x : Input n)
    (h : ∀ p, p ∉ ps → saved p = x p) : (scan ps saved).run x = (target x, ps) := by
  induction ps generalizing saved with
  | nil =>
    have : saved = x := funext fun p => h p (by simp)
    subst saved
    rfl
  | cons a rest ih =>
    simp only [scan, Tree.run]
    rw [ih]
    · intro p hp
      split
      · subst p; rfl
      · exact h p (by simp_all)

/-- Tight worst-case byte-query complexity. This is not a bound on CPU work. -/
theorem tight (n : Nat) :
    (∀ t : Tree n, Correct t → 2 * n ≤ (t.run (fun _ => 0)).2.length) ∧
    (∃ t : Tree n, Correct t ∧ ∀ x, (t.run x).2.length = 2 * n) := by
  constructor
  · intro t ht
    exact lower_bound t ht _ ((target_zero _).mpr fun _ => rfl)
  · let t := scan (addresses n) (fun _ => 0)
    have run (x : Input n) : t.run x = (target x, addresses n) := by
      apply scan_run
      rintro ⟨s, i⟩ h
      cases s <;> simp [addresses, List.mem_finRange] at h
    exact ⟨t, fun x => by rw [run], fun x => by rw [run]; exact size n⟩

end FormLang.MyersReads
