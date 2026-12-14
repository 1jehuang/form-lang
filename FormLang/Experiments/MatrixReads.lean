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

def flip (a : Address n) : Input n := fun p => if p = a then 1 else 0

/-- A single flip changes at least one distance, independently of evaluation. -/
theorem flip_changes (hn : Paired n) (a : Address n) :
    ∃ j i, j ≠ i ∧ target (fun _ : Address n => 0) j i ≠ target (flip a) j i := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, ne, len⟩ := hn i (Nat.zero_lt_of_lt k.isLt)
  let x : Input n := fun _ => 0
  let y : Input n := fun p => if p = ⟨i, k⟩ then 1 else 0
  refine ⟨j,i,ne,?_⟩
  change target x j i ≠ target y j i
  intro eq
  have zx (u : Fin m) : word x u = List.replicate (n u) 0 := by
    apply List.ext_getElem <;> simp [word, x]
  have zy : word y j = List.replicate (n j) 0 := by
    apply List.ext_getElem <;> simp [word, y, ne]
  rw [target, target, zx, zy, unary, unary, zx, List.length_replicate,
    List.count_replicate_self] at eq
  have size : (word y i).length = n i := by simp [word]
  have bound := List.count_le_length (a := (0 : UInt8)) (l := word y i)
  have all : (word y i).count 0 = (word y i).length := by omega
  have one : (1 : UInt8) ∈ word y i := by
    apply List.mem_ofFn.mpr
    exact ⟨k, by simp [y]⟩
  exact absurd (List.count_eq_length.mp all 1 one) (by decide)

/-- Flipping a skipped byte increases distance to a no-shorter all-zero word. -/
theorem reads_every (hn : Paired n) (t : Tree n) (ht : Correct t)
    (a : Address n) : a ∈ (t.run (fun _ => 0)).2 := by
  obtain ⟨j,i,_,diff⟩ := flip_changes hn a
  apply Decidable.byContradiction
  intro missed
  have same := agree t (fun _ => 0) (flip a) fun p hp => by
    have h : p ≠ a := by rintro rfl; contradiction
    simp [flip, h]
  exact diff (by rw [← ht, same, ht])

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

theorem paired72 : Paired shape72 := by
    have bounded : ∀ i, shape72 i ≤ 750 := by decide
    intro i _
    by_cases h : i = 71
    · subst i
      exact ⟨70, by decide, by decide⟩
    · exact ⟨71, Ne.symm h, bounded i⟩

theorem tight72 :
    (∀ t : Tree shape72, Correct t → 9687 ≤ (t.run (fun _ => 0)).2.length) ∧
    (∃ t : Tree shape72, Correct t ∧ ∀ x, (t.run x).2.length = 9687) := by
  have total : bytes shape72 = 9687 := by decide
  rw [← total]
  exact ⟨(tight shape72).1 paired72, (tight shape72).2⟩

/-- A set of coordinates determines the answer at x if every completion agrees.
No algorithm, gate set, query granularity or implementation cost is specified. -/
def Determines {R : Type} (f : Input n → R) (x : Input n) (s : Address n → Prop) :=
  ∀ y, (∀ a, s a → x a = y a) → f x = f y

private theorem sum_mono_strict {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum ∧
    (∀ i ∈ xs, f i < g i → (xs.map f).sum < (xs.map g).sum) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    exact ⟨Nat.add_le_add (h a) ih.1, fun i hi lt => by
      rcases hi with rfl | hm
      · exact Nat.add_lt_add_of_lt_of_le lt ih.1
      · exact Nat.add_lt_add_of_le_of_lt (h a) (ih.2 i hm lt)⟩

def entry (x : Input n) (i j : Fin m) := if i < j then target x i j else 0

def checksum (x : Input n) :=
  ((List.finRange m).map fun i => ((List.finRange m).map (entry x i)).sum).sum

private theorem least (x : Input n) (i j : Fin m) :
    target (fun _ : Address n => 0) i j ≤ target x i j := by
  let z : Input n := fun _ => 0
  have hz (u : Fin m) : word z u = List.replicate (n u) 0 := by
    apply List.ext_getElem <;> simp [word,z]
  have h := length_lb (word x i) (word x j)
  have k := length_lb (word x j) (word x i)
  rw [symmetric (word x j)] at k
  have size (u : Fin m) : (word x u).length = n u := by simp [word]
  rw [size,size] at h k
  change target z i j ≤ _
  rw [target,target,hz,hz,unary,List.length_replicate,List.count_replicate_self]
  omega

theorem checksum_flip (hn : Paired n) (a : Address n) :
    checksum (fun _ : Address n => 0) < checksum (flip a) := by
  let z : Input n := fun _ => 0
  let y := flip a
  have le (i j) : entry z i j ≤ entry y i j := by
    unfold entry; split
    · exact least y i j
    · exact Nat.le_refl _
  have rows (i) := sum_mono_strict _ _ (List.finRange m) (le i)
  have strict (i j) (lt : i < j) (d : target z i j ≠ target y i j) : checksum z < checksum y := by
    apply (sum_mono_strict _ _ (List.finRange m) (fun k => (rows k).1)).2 i (List.mem_finRange _)
    apply (rows i).2 j (List.mem_finRange _)
    simp only [entry, ite_eq_left lt]
    exact Nat.lt_of_le_of_ne (least y i j) d
  obtain ⟨i,j,ne,d⟩ := flip_changes hn a
  rcases (show i < j ∨ j < i by omega) with l|l
  · exact strict i j l d
  · apply strict j i l
    rw [target,target,symmetric (word z j),symmetric (word y j)]
    exact d

/-- Even a checksum-only answer forces every coordinate at the zero input. -/
theorem necessary (hn : Paired n) {R : Type} (f : Input n → R) (decode : R → Nat)
    (ok : ∀ x, decode (f x) = checksum x) (s : Address n → Prop)
    (cert : Determines f (fun _ => 0) s) (a : Address n) : s a := by
  apply Classical.byContradiction
  intro missing
  have same := cert (flip a) fun b hb => by
    have h : b ≠ a := by rintro rfl; contradiction
    simp [flip,h]
  exact (Nat.ne_of_lt (checksum_flip hn a)) (by rw [← ok, same, ok])

theorem certificate72 {R : Type} (f : Input shape72 → R) (decode : R → Nat)
    (ok : ∀ x, decode (f x) = checksum x) :
    (∀ s : List (Address shape72), Determines f (fun _ => 0) (· ∈ s) → 9687 ≤ s.length) ∧
    (∃ s : List (Address shape72), s.length = 9687 ∧ ∀ x, Determines f x (· ∈ s)) := by
  have count : (addresses shape72).length = 9687 := (size shape72).trans (by decide)
  constructor
  · intro s h
    rw [← count]
    exact (distinct shape72).length_le_of_subset fun a _ => necessary paired72 f decode ok _ h a
  · refine ⟨addresses shape72, count, fun x y h => congrArg f (funext ?_)⟩
    rintro ⟨i,k⟩
    exact h _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩)

end FormLang.MatrixReads
