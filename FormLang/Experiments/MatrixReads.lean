import FormLang.Experiments.MyersState

namespace FormLang.MatrixReads

open MyersUnary

variable {m : Nat}

abbrev Address (n : Fin m → Nat) := (i : Fin m) × Fin (n i)
abbrev Input (n : Fin m → Nat) := Address n → UInt8
abbrev Matrix (m : Nat) := Fin m → Fin m → Nat

variable {n : Fin m → Nat}

def word (x : Input n) (i : Fin m) := List.ofFn fun k => x ⟨i, k⟩

def target (x : Input n) : Matrix m := fun i j => distance (word x i) (word x j)

def Paired (n : Fin m → Nat) := ∀ i, 0 < n i → ∃ j, j ≠ i ∧ n i ≤ n j

def bytes (n : Fin m → Nat) := ((List.finRange m).map n).sum

/-- Deterministic adaptive algorithms with one byte per query and free computation.
A leaf fixes its answer without further access to the input. -/
inductive Tree (n : Fin m → Nat) where
  | answer (value : Matrix m)
  | query (addr : Address n) (next : UInt8 → Tree n)

def Tree.run (x : Input n) : Tree n → Matrix m × List (Address n)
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

/-- Flipping a skipped byte increases distance to a no-shorter all-zero word. -/
theorem reads_every (hn : Paired n) (t : Tree n) (ht : Correct t)
    (a : Address n) : a ∈ (t.run (fun _ => 0)).2 := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, ne, len⟩ := hn i (Nat.zero_lt_of_lt k.isLt)
  let x : Input n := fun _ => 0
  let y : Input n := fun p => if p = ⟨i, k⟩ then 1 else 0
  apply Decidable.byContradiction
  intro missed
  have same := agree t x y fun p hp => by
    have h : p ≠ ⟨i, k⟩ := by rintro rfl; contradiction
    simp [x, y, h]
  have zx (u : Fin m) : word x u = List.replicate (n u) 0 := by
    apply List.ext_getElem <;> simp [word, x]
  have zy : word y j = List.replicate (n j) 0 := by
    apply List.ext_getElem <;> simp [word, y, ne]
  have eq : target x j i = target y j i := by rw [← ht, same, ht]
  rw [target, target, zx, zy, unary, unary, zx, List.length_replicate,
    List.count_replicate_self] at eq
  have size : (word y i).length = n i := by simp [word]
  have bound := List.count_le_length (a := (0 : UInt8)) (l := word y i)
  have all : (word y i).count 0 = (word y i).length := by omega
  have one : (1 : UInt8) ∈ word y i := by
    apply List.mem_ofFn.mpr
    exact ⟨k, by simp [y]⟩
  exact absurd (List.count_eq_length.mp all 1 one) (by decide)

private def addresses (n : Fin m → Nat) : List (Address n) :=
  (List.finRange m).flatMap fun i => (List.finRange (n i)).map (Sigma.mk i)

private theorem size (n : Fin m → Nat) : (addresses n).length = bytes n := by
  simp [addresses, List.length_flatMap, bytes]

private theorem distinct (n : Fin m → Nat) : (addresses n).Nodup := by
  rw [addresses, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    apply (List.nodup_finRange (n i)).imp
    intro a b h e
    exact h (by cases e; rfl)
  · apply (List.nodup_finRange m).imp
    intro i j h a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact fun e => h (congrArg Sigma.fst e)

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
theorem tight (n : Fin m → Nat) :
    (Paired n → ∀ t : Tree n, Correct t → bytes n ≤ (t.run (fun _ => 0)).2.length) ∧
    (∃ t : Tree n, Correct t ∧ ∀ x, (t.run x).2.length = bytes n) := by
  constructor
  · intro hn t ht
    rw [← size]
    exact (distinct n).length_le_of_subset fun a _ => reads_every hn t ht a
  · let t := scan (addresses n) (fun _ => 0)
    have run (x : Input n) : t.run x = (target x, addresses n) := by
      apply scan_run
      rintro ⟨s, i⟩ h
      exact False.elim (h (List.mem_flatMap.mpr ⟨s, List.mem_finRange _,
        List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩⟩))
    exact ⟨t, fun x => by rw [run], fun x => by rw [run]; exact size n⟩

/-- Sorted lengths from run 14e9ec22f10c. Contents are not fixed. -/
def shape72 (i : Fin 72) : Nat :=
  ([3, 9, 10, 10, 10, 11, 13, 13, 14, 14, 15, 16, 17, 19, 21, 21, 22, 24,
    25, 26, 26, 29, 29, 29, 29, 29, 30, 32, 32, 33, 33, 34, 35, 37, 37, 38,
    38, 39, 39, 40, 42, 44, 45, 46, 46, 48, 52, 52, 52, 52, 53, 56, 57, 57,
    58, 62, 71, 73, 97, 146, 234, 255, 258, 750, 750, 750, 750, 750, 750, 750,
    750, 750] : List Nat).get i

theorem tight72 :
    (∀ t : Tree shape72, Correct t → 9687 ≤ (t.run (fun _ => 0)).2.length) ∧
    (∃ t : Tree shape72, Correct t ∧ ∀ x, (t.run x).2.length = 9687) := by
  have paired : Paired shape72 := by
    have bounded : ∀ i, shape72 i ≤ 750 := by decide
    intro i _
    by_cases h : i = 71
    · subst i
      exact ⟨70, by decide, by decide⟩
    · exact ⟨71, Ne.symm h, bounded i⟩
  have total : bytes shape72 = 9687 := by decide
  rw [← total]
  exact ⟨(tight shape72).1 paired, (tight shape72).2⟩

end FormLang.MatrixReads
