import FormLang.KernelLevelRam

/-!
# Metered `level_lookup` and `level_equal` on RAM

An attempt records a consecutive prefix of offsets starting at zero. The
only early exit inside the 80 comparisons is a mismatch or no remaining
fuel. The structural bound 213 is a termination device, not a capacity test:
`scan_spec` rules out `.badCursor` with a represented pool, including a full
one. Neither the size nor any `Table` is an input to `lookup`.
-/
namespace FormLang.KernelLevel.Ram

/-- First unequal offset in `[q,q+n)`. `n` is capped by the available fuel. -/
def mismatch (m : Mem) (p q : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    if load m (p+q) = load m (16760064+q) then mismatch m p (q+1) n
    else some q

structure Attempt where
  p : Nat
  words : Nat
  different : Bool

inductive Stop where
  | hit (p : Nat)
  | fresh (p : Nat)
  | spent
  | badCursor

structure Search where
  stop : Stop
  left : Nat
  attempts : List Attempt

def Search.charge (t : Search) : Nat := (t.attempts.map Attempt.words).sum

def Search.record (t : Search) (a : Attempt) := { t with attempts := a :: t.attempts }

/-- The cursor test precedes *every* candidate, even after the 213th miss
or after the last unit of fuel was just used to discover a mismatch. -/
def scan (m : Mem) (p fuel : Nat) : Nat → Search
  | 0 => ⟨if p = load m 9915 then .fresh p else .badCursor, fuel, []⟩
  | slots+1 =>
    if p = load m 9915 then ⟨.fresh p, fuel, []⟩
    else
      let n := min fuel 80
      match mismatch m p 0 n with
      | none => ⟨if fuel < 80 then .spent else .hit p, fuel-n, [⟨p, n, false⟩]⟩
      | some q => (scan m (p+80) (fuel-(q+1)) slots).record ⟨p, q+1, true⟩

/-- `level_intern` precharges 80 even for a cache-independent hit. -/
def lookup (m : Mem) (fuel : Nat) : Search :=
  if fuel < 80 then ⟨.spent, fuel, []⟩ else scan m 16760144 (fuel-80) 213

variable {m : Mem} {p q n d i fuel slots : Nat} {P : Pool} {u v : Table}
  {a : Attempt} {t : Search}

theorem mismatch_none : mismatch m p q n = none ↔
    ∀ k, q ≤ k → k < q+n → load m (p+k) = load m (16760064+k) := by
  induction n generalizing q with
  | zero => exact ⟨fun _ _ _ _ => by omega, fun _ => rfl⟩
  | succ n ih =>
    rw [mismatch]
    split
    · next eq =>
      rw [ih]
      constructor
      · intro h k lo hi
        by_cases here : k = q
        · exact here.symm ▸ eq
        · exact h k (by omega) (by omega)
      · exact fun h k lo hi => h k (by omega) (by omega)
    · next ne =>
      exact ⟨by simp, fun h => False.elim (ne (h q (by omega) (by omega)))⟩

theorem mismatch_some (h : mismatch m p q n = some d) :
    q ≤ d ∧ d < q+n ∧ load m (p+d) ≠ load m (16760064+d) ∧
    ∀ k, q ≤ k → k < d → load m (p+k) = load m (16760064+k) := by
  induction n generalizing q with
  | zero => contradiction
  | succ n ih =>
    rw [mismatch] at h
    split at h
    · next eq =>
      obtain ⟨lo, hi, diff, before⟩ := ih h
      refine ⟨by omega, by omega, diff, ?_⟩
      intro k hk lt
      by_cases here : k = q
      · exact here.symm ▸ eq
      · exact before k (by omega) lt
    · next ne =>
      cases h
      exact ⟨by omega, by omega, ne, fun _ _ _ => by omega⟩

/-- `different = true` means *exactly* the last comparison failed. -/
structure Attempt.Checked (m : Mem) (i : Nat) (a : Attempt) : Prop where
  base : a.p = address i
  size : a.words ≤ 80
  compared : ∀ q, q < a.words → (load m (a.p+q) = load m (16760064+q) ↔
    a.different = false ∨ q+1 < a.words)

/-- Abstract first occurrence or end of a suffix starting at table `i`. -/
def target (P : Pool) (u : Table) (i : Nat) : Stop :=
  if P.idxOf u < P.length then .hit (address (i + P.idxOf u))
  else .fresh (address (i + P.length))

structure Checked (m : Mem) (P : Pool) (u : Table) (i fuel : Nat) (t : Search) : Prop where
  path : ∀ j a, t.attempts[j]? = some a → j < P.length ∧ a.Checked m (i+j)
  balance : t.left + t.charge = fuel
  cost : t.charge ≤ 80 * P.length
  stop : t.stop = target P u i ∨ (t.stop = .spent ∧ t.left = 0 ∧ fuel < 80 * P.length)

private theorem target_next (ne : v ≠ u) : target (v :: P) u i = target P u (i+1) := by
  simp only [target, List.idxOf_cons, beq_iff_eq, ne, ite_false, List.length_cons,
    Nat.succ_lt_succ_iff, ← Nat.add_assoc]
  rw [Nat.add_right_comm i 1, Nat.add_right_comm i 1]

private theorem Checked.next (h : Checked m P u (i+1) (fuel-a.words) t)
    (ne : v ≠ u) (first : a.Checked m i) (paid : a.words ≤ fuel) :
    Checked m (v :: P) u i fuel (t.record a) := by
  have eq : (t.record a).charge = a.words + t.charge := by simp [Search.charge, Search.record]
  have small := first.size
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j b seen
    cases j with
    | zero =>
      change some a = some b at seen
      cases seen
      exact ⟨by simp, first⟩
    | succ j =>
      obtain ⟨lt, good⟩ := h.path j b seen
      rw [List.length_cons, Nat.succ_lt_succ_iff, ← Nat.add_assoc, Nat.add_right_comm]
      exact ⟨lt, good⟩
  · rw [eq]
    change t.left + (a.words + t.charge) = fuel
    have := h.balance
    omega
  · rw [eq, List.length_cons]
    have := h.cost
    omega
  · rw [target_next ne, List.length_cons]
    rcases h.stop with done | ⟨spent, zero, lt⟩
    · exact .inl done
    · exact .inr ⟨spent, zero, by omega⟩

private theorem scan_same (tmp : Block m 16760064 u) (head : Block m (address i) v)
    (same : mismatch m (address i) 0 (min fuel 80) = none) :
    Checked m (v :: P) u i fuel
      ⟨if fuel < 80 then .spent else .hit (address i), fuel - min fuel 80,
        [⟨address i, min fuel 80, false⟩]⟩ := by
  have agree := mismatch_none.mp same
  have first : Attempt.Checked m i ⟨address i, min fuel 80, false⟩ := by
    refine ⟨rfl, Nat.min_le_right _ _, ?_⟩
    intro k hk
    exact ⟨fun _ => .inl rfl, fun _ => agree k (Nat.zero_le _) (by rw [Nat.zero_add]; exact hk)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j a seen
    cases j with
    | zero => cases seen; exact ⟨by simp, first⟩
    | succ j => simp at seen
  · simp [Search.charge, Nat.sub_add_cancel (Nat.min_le_left fuel 80)]
  · simp only [Search.charge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons]
    omega
  · by_cases short : fuel < 80
    · right
      simp [short, Nat.min_eq_left (Nat.le_of_lt short)]
      omega
    · have eq : v = u := by
        apply (Table.words_iff v u).mp
        intro k
        rw [← head k, ← tmp k]
        exact agree k.val (Nat.zero_le _) (by omega)
      left
      simp [target, short, eq]

private theorem scan_spec (tmp : Block m 16760064 u) (size : P.length ≤ slots)
    (cursor : load m 9915 = address (i + P.length))
    (entry : ∀ j v, P[j]? = some v → Block m (address (i+j)) v) :
    Checked m P u i fuel (scan m (address i) fuel slots) := by
  induction P generalizing i fuel slots with
  | nil =>
    cases slots <;> constructor <;> simp [scan, cursor, Search.charge, target]
  | cons v P ih =>
    cases slots with
    | zero => simp at size
    | succ slots =>
      have head := entry 0 v rfl
      have more : address i ≠ load m 9915 := by
        rw [cursor, List.length_cons]
        unfold address
        omega
      rw [scan, ite_eq_right more]
      dsimp only
      cases cmp : mismatch m (address i) 0 (min fuel 80) with
      | none => exact scan_same tmp head cmp
      | some q =>
        obtain ⟨_, lt, diff, before⟩ := mismatch_some cmp
        have ne : v ≠ u := by
          rintro rfl
          exact diff ((head ⟨q, by omega⟩).trans (tmp ⟨q, by omega⟩).symm)
        have first : Attempt.Checked m i ⟨address i, q+1, true⟩ := by
          refine ⟨rfl, by dsimp; omega, ?_⟩
          intro k hk
          simp only [Bool.true_eq_false, false_or, Nat.succ_lt_succ_iff] at hk ⊢
          constructor
          · intro eq
            by_cases last : k = q
            · subst k; contradiction
            · omega
          · exact before k (Nat.zero_le _)
        simp only [List.length_cons, Nat.succ_le_succ_iff] at size
        rw [address_step]
        refine Checked.next (ih size ?_ ?_) ne first (by dsimp; omega)
        · rw [cursor, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
        · intro j w slot
          rw [Nat.add_right_comm, Nat.add_assoc]
          exact entry (j+1) w slot

/-- After the fixed precharge, every attempt is checked even on an early
out-of-fuel path. `charge` counts comparisons, not whole tables. -/
theorem lookup_spec (rep : Rep m P) (tmp : Block m 16760064 u) (paid : 80 ≤ fuel) :
    Checked m P u 0 (fuel-80) (lookup m fuel) := by
  rw [lookup, ite_eq_right (by omega)]
  exact scan_spec (i := 0) tmp rep.cap (by simpa using rep.cursor) (by simpa using rep.entry)

/-- Neither side of any comparison can read an unallocated word. The two
actual values agree with their represented table offsets and fit RV64. -/
theorem lookup_read (rep : Rep m P) (tmp : Block m 16760064 u)
    (tried : (lookup m fuel).attempts[i]? = some a) (read : q < a.words) :
    i < P.length ∧ a.p = address i ∧ q < 80 ∧
    16760064+q < 16760144 ∧ a.p+q < load m 9915 ∧ load m 9915 < 16777216 ∧
    load m (a.p+q) < 2^64 ∧ load m (16760064+q) < 2^64 ∧
    ∃ (v : Table) (k : Fin 80), P[i]? = some v ∧ k.val = q ∧
      load m (a.p+q) = v.word k ∧ load m (16760064+q) = u.word k := by
  by_cases paid : 80 ≤ fuel
  · obtain ⟨lt, checked⟩ := (lookup_spec rep tmp paid).path i a tried
    have base : a.p = address i := by simpa using checked.base
    have bound := Nat.lt_of_lt_of_le read checked.size
    have slot := List.getElem?_eq_getElem lt
    refine ⟨lt, base, bound, by omega, ?_, ?_, rep.fits _, rep.fits _,
      P[i], ⟨q, bound⟩, slot, rfl, ?_, tmp ⟨q, bound⟩⟩
    · rw [base, rep.cursor]
      unfold address
      omega
    · have := rep.bounds
      omega
    · rw [base]
      exact rep.entry i _ slot ⟨q, bound⟩
  · simp [lookup, Nat.lt_of_not_le paid] at tried

end FormLang.KernelLevel.Ram
