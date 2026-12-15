import FormLang.Simd.RelocationLayout

/-!
# Two-pass branch relocation in `bootstrap/simd.form`

`markers` is the consecutive sequence of writes at 8900000, including
both `record` and `validate`. It is not a partial inverse supplied by the
caller. `retarget` models the scalar-PC arithmetic at `record` and the
map lookup and sign checks at `resolve` after all entries have been set.
-/
namespace FormLang.Simd.Relocation

variable {p : List Row} {i j k m q : Nat} {r : Row} {back : Bool}

private def markersFrom : Nat → List Row → List Nat
  | row, [] => [row + 1]
  | row, a :: rest =>
    ((row + 1) :: List.replicate (a.old.length - 1) 0) ++ markersFrom (row + 1) rest

def markers (p : List Row) := markersFrom 0 p

private theorem chunk_length (row : Nat) (a : Row) :
    ((row+1) :: List.replicate (a.old.length - 1) 0).length = a.old.length := by
  rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel a.old_pos]

/-- Every old PC, *including* the terminal, gets written on every pass.
There are no uninitialized or stale entries in the lookup range. -/
theorem markers_length (p : List Row) : (markers p).length = (reserve p).length + 1 := by
  unfold markers
  generalize 0 = base
  induction p generalizing base with
  | nil => rfl
  | cons a p ih =>
    rw [markersFrom, List.length_append, chunk_length, ih]
    simp [reserve, Nat.add_assoc]

private theorem markers_tail (base : Nat) (a : Row) (p : List Row) (k : Nat) :
    (markersFrom base (a :: p))[a.old.length + k]? = (markersFrom (base+1) p)[k]? := by
  rw [markersFrom, List.getElem?_append_right (by rw [chunk_length]; omega),
    chunk_length, Nat.add_sub_cancel_left]

private theorem head_interior (base : Nat) (a : Row) (p : List Row)
    (pos : 0 < k) (lt : k < a.old.length) : (markersFrom base (a :: p))[k]? = some 0 := by
  rw [markersFrom, List.getElem?_append_left (by rw [chunk_length]; exact lt)]
  cases k with
  | zero => omega
  | succ k => rw [List.getElem?_cons_succ, List.getElem?_replicate_of_lt (by omega)]

private theorem pc_cons (a : Row) (p : List Row) (i : Nat) :
    oldPC (a :: p) (i+1) = a.old.length + oldPC p i := by simp [oldPC, reserve]

theorem marker_boundary (hi : i ≤ p.length) : (markers p)[oldPC p i]? = some (i+1) := by
  suffices ∀ base, (markersFrom base p)[oldPC p i]? = some (base + i + 1) by
    simpa [markers] using this 0
  induction i generalizing p with
  | zero => intro base; cases p <;> rfl
  | succ i ih =>
    cases p with
    | nil => simp at hi
    | cons a p =>
      intro base
      rw [pc_cons, markers_tail, ih (by simpa using hi)]
      congr 1; omega

theorem marker_interior (h : p[i]? = some r) (pos : 0 < k) (lt : k < r.old.length) :
    (markers p)[oldPC p i + k]? = some 0 := by
  suffices ∀ base, (markersFrom base p)[oldPC p i + k]? = some 0 from this 0
  intro base
  induction i generalizing p base with
  | zero =>
    cases p with
    | nil => contradiction
    | cons a p =>
      have e : a = r := Option.some.inj h
      subst a
      rw [oldPC_zero, Nat.zero_add]
      exact head_interior base r p pos lt
  | succ i ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      rw [pc_cons, Nat.add_assoc, markers_tail]
      exact ih h _

private theorem marker_origin {base t : Nat} (h : (markersFrom base p)[k]? = some (t+1)) :
    ∃ i, i ≤ p.length ∧ k = oldPC p i := by
  induction p generalizing k base with
  | nil =>
    have le := (List.getElem?_eq_some_iff.mp h).choose
    change k < 1 at le
    exact ⟨0, Nat.le_refl _, by rw [oldPC_zero]; omega⟩
  | cons a p ih =>
    by_cases zero : k = 0
    · exact ⟨0, Nat.zero_le _, zero⟩
    by_cases lt : k < a.old.length
    · rw [head_interior base a p (by omega) lt] at h; simp at h
    rw [show k = a.old.length + (k - a.old.length) by omega, markers_tail] at h
    obtain ⟨i, hi, e⟩ := ih h
    exact ⟨i+1, Nat.succ_le_succ hi, by rw [pc_cons, ← e]; omega⟩

/-- Exact inverse, without a well-targeted-branch hypothesis. The marker at
zero is valid as a *source*, but the `resolve` loop forbids it as a target. -/
theorem marker_iff : (markers p)[k]? = some (j+1) ↔ j ≤ p.length ∧ k = oldPC p j := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := marker_origin (base := 0) h
    rw [marker_boundary hi] at h
    have e := Nat.succ.inj (Option.some.inj h)
    subst j
    exact ⟨hi, rfl⟩
  · rintro ⟨hi, rfl⟩; exact marker_boundary hi

/-- The bounds checks precede the lookup. `some 0` is the removed-slot
sentinel; nonzero values encode the compact target plus one. -/
def lookup (p : List Row) (k : Nat) : Option Nat :=
  if k = 0 ∨ k > (reserve p).length then none else
  match (markers p)[k]? with
  | some (j+1) => some j
  | _ => none

theorem lookup_iff : lookup p k = some j ↔ 0 < j ∧ j ≤ p.length ∧ k = oldPC p j := by
  constructor
  · unfold lookup
    split
    · simp
    rename_i bound
    split
    · rename_i a ha
      obtain ⟨le, eq⟩ := marker_iff.mp ha
      intro same
      cases same
      cases j with
      | zero => rw [oldPC_zero] at eq; omega
      | succ => exact ⟨by omega, le, eq⟩
    · simp
  · rintro ⟨pos, le, rfl⟩
    have nz := oldPC_strict pos le
    rw [oldPC_zero] at nz
    have bound := oldPC_le le
    rw [lookup, ite_eq_right (by omega), marker_boundary le]

theorem lookup_interior (h : p[i]? = some r) (pos : 0 < k) (lt : k < r.old.length) :
    lookup p (oldPC p i + k) = none := by
  rw [lookup, marker_interior h pos lt]; split <;> rfl

theorem lookup_terminal (p : List Row) (nonempty : 0 < p.length) :
    lookup p (reserve p).length = some p.length :=
  lookup_iff.mpr ⟨nonempty, Nat.le_refl _, (oldPC_terminal p).symm⟩

/-- `resolve`, `back` and `forward`: a negative zero cannot be published. -/
def resolve (p : List Row) (i k : Nat) (back : Bool) : Option Nat := do
  let j ← lookup p k
  if back then
    if j ≥ i then none else some (i - j)
  else
    if j < i then none else some (j - i)

/-- Before `emit`, the magnitude field is converted to an absolute old PC.
The second pass uses the compact source index `i`, not that old PC. -/
def retarget (p : List Row) (i : Nat) (back : Bool) (m : Nat) : Option Nat :=
  if m > 16384 then none else
  let pc := oldPC p i
  if back then
    if m > pc then none else resolve p i (pc - m) true
  else resolve p i (pc + m) false

theorem forward_iff : retarget p i false m = some q ↔
    m ≤ 16384 ∧ lookup p (oldPC p i + m) = some (i + q) := by
  simp only [retarget, Bool.false_eq_true, ↓reduceIte, resolve, bind]
  split
  · simp; omega
  rename_i small
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j, hj, e⟩
    split at e
    · contradiction
    have := Option.some.inj e
    exact ⟨by omega, by rw [show i+q = j by omega, hj]⟩
  · rintro ⟨_, goal⟩
    exact ⟨_, goal, by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]⟩

theorem backward_iff : retarget p i true m = some q ↔
    m ≤ 16384 ∧ m ≤ oldPC p i ∧ 0 < q ∧ q ≤ i ∧ lookup p (oldPC p i - m) = some (i - q) := by
  simp only [retarget, ↓reduceIte, resolve, bind]
  split
  · simp; omega
  split
  · simp; omega
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j, hj, e⟩
    split at e
    · contradiction
    have := Option.some.inj e
    exact ⟨by omega, by omega, by omega, by omega, by rw [show i-q = j by omega, hj]⟩
  · rintro ⟨_, _, pos, bound, goal⟩
    exact ⟨_, goal, by rw [ite_eq_right (by omega)]; congr 1; omega⟩

/-- A forward source edge, including a self edge or a jump to the terminal.
The ordering and output magnitude are *derived* from the old destination. -/
theorem forward (size : (reserve p).length ≤ 16384) (hi : i < p.length)
    (pos : 0 < j) (hj : j ≤ p.length) (edge : oldPC p i + m = oldPC p j) :
    retarget p i false m = some (j-i) ∧ i + (j-i) = j := by
  have le : i ≤ j := by
    apply Nat.le_of_not_gt
    intro lt
    have := oldPC_strict lt (Nat.le_of_lt hi)
    omega
  have eq : i + (j-i) = j := by omega
  have bound := oldPC_le hj
  rw [forward_iff, eq, lookup_iff]
  exact ⟨⟨by omega, pos, hj, edge⟩, rfl⟩

/-- A canonical backward jump. Negative zero is not a backward edge. -/
theorem backward (size : (reserve p).length ≤ 16384) (hi : i < p.length)
    (pos : 0 < j) (hj : j ≤ p.length) (nz : 0 < m) (edge : oldPC p i = oldPC p j + m) :
    retarget p i true m = some (i-j) ∧ 0 < i-j ∧ i - (i-j) = j := by
  have lt : j < i := by
    by_cases e : i = j
    · subst j; omega
    apply Nat.lt_of_not_ge
    intro le
    have := oldPC_strict (show i < j by omega) hj
    omega
  have bound := oldPC_lt hi
  rw [backward_iff, lookup_iff, show i - (i-j) = j by omega]
  omega

def signed (back : Bool) (m : Nat) : Int := if back then -(m : Int) else m

/-- Conversely, every published magnitude identifies the same boundary in
the two coordinate systems. In particular it cannot alias an interior. -/
theorem retarget_sound (h : retarget p i back m = some q) :
    ∃ j, 0 < j ∧ j ≤ p.length ∧ (oldPC p i : Int) + signed back m = oldPC p j ∧
      (i : Int) + signed back q = j ∧ (back = true → 0 < q) := by
  cases back with
  | false =>
    rw [forward_iff, lookup_iff] at h
    refine ⟨i+q, h.2.1, h.2.2.1, ?_⟩
    simp [signed, ← h.2.2.2]
  | true =>
    rw [backward_iff, lookup_iff] at h
    obtain ⟨_, le, pos, bound, dst, len, addr⟩ := h
    refine ⟨i-q, dst, len, ?_⟩
    simp only [signed, ↓reduceIte]; omega

theorem retarget_interior {a : Nat} (h : p[j]? = some r) (pos : 0 < a) (lt : a < r.old.length)
    (edge : (oldPC p i : Int) + signed back m = ↑(oldPC p j + a)) :
    retarget p i back m = none := by
  cases e : retarget p i back m with
  | none => rfl
  | some q =>
    obtain ⟨t, ht, le, eq, _⟩ := retarget_sound e
    have miss := lookup_interior h pos lt
    have hit : lookup p (oldPC p j + a) = some t := lookup_iff.mpr ⟨ht, le, by omega⟩
    rw [miss] at hit; contradiction

end FormLang.Simd.Relocation
