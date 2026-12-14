import FormLang.Experiments.Utf8Spec

namespace FormLang.Utf8.State

/- Total deterministic byte streams with a final acceptance test. Codes 0..3 count
pending continuations, 4..7 remember E0/ED/F0/F4, and 8 permanently rejects. -/
private def pack (p : Nat) (need more : Bool) : Fin 9 :=
  if p = 224 then 4 else if p = 237 then 5 else
  if p = 240 then 6 else if p = 244 then 7 else
  if 240 ≤ p then 3 else if 224 ≤ p ∨ more then 2 else
  if 192 ≤ p ∨ need then 1 else 0

private def summary (p q r : Nat) := pack p (decide (224 ≤ q ∨ 240 ≤ r)) (decide (240 ≤ q))
private def next (s : Fin 9) := decide (2 ≤ s.val)
private def later (s : Fin 9) := decide (s.val = 3 ∨ 6 ≤ s.val)
private def allowed (s : Fin 9) (x : Nat) :=
  decide (s.val ≠ 8 ∧ (x < 192 ∨ 194 ≤ x ∧ x ≤ 244) ∧
    (128 ≤ x ∧ x < 192 ↔ s.val ≠ 0) ∧
    (s.val = 4 → 160 ≤ x) ∧ (s.val = 5 → x < 160) ∧
    (s.val = 6 → 144 ≤ x) ∧ (s.val = 7 → x < 144))

def step (s : Fin 9) (x : UInt8) : Fin 9 :=
  if allowed s x.toNat then pack x.toNat (next s) (later s) else 8

private theorem properties (p q r : Nat) :
    let s := summary p q r
    (s.val = 0 ↔ ¬ Need p q r) ∧ s.val ≠ 8 ∧
    (s.val = 4 ↔ p = 224) ∧ (s.val = 5 ↔ p = 237) ∧
    (s.val = 6 ↔ p = 240) ∧ (s.val = 7 ↔ p = 244) ∧
    next s = decide (224 ≤ p ∨ 240 ≤ q) ∧ later s = decide (240 ≤ p) := by
  simp only [summary, pack, Need, next, later, decide_eq_true_eq, decide_eq_decide]
  repeat' split
  all_goals grind

private theorem sink (xs : List UInt8) : xs.foldl step 8 = 8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : step 8 x = 8 := by simp [step, allowed, show (8 : Fin 9).val = 8 from rfl]
    rw [List.foldl_cons, h, ih]

private theorem run (xs : List UInt8) (p q r : Nat) :
    xs.foldl step (summary p q r) = 0 ↔ Scan p q r xs := by
  induction xs generalizing p q r
  all_goals obtain ⟨h0, h8, h4, h5, h6, h7, hn, hl⟩ := properties p q r
  case nil => rw [List.foldl_nil, Scan, Fin.ext_iff]; exact h0
  case cons x xs ih =>
    rw [List.foldl_cons, step, hn, hl, Scan]
    split
    · rename_i h
      simp only [allowed, decide_eq_true_eq, h8, h4, h5, h6, h7, ne_eq, h0, Classical.not_not, not_false_eq_true, true_and] at h
      rw [← ih x.toNat p q]
      exact ⟨fun ht => ⟨h.1, h.2.1, h.2.2, ht⟩, fun ht => ht.2.2.2⟩
    · rename_i h
      rw [sink]
      simp only [allowed, decide_eq_true_eq, h8, h4, h5, h6, h7, ne_eq, h0, Classical.not_not, not_false_eq_true, true_and] at h
      simp [Cont, Second]
      grind

theorem correct (xs : List UInt8) : xs.foldl step 0 = 0 ↔ Valid xs :=
  (run xs 0 0 0).trans (local_iff_valid xs)

def prefixes : List (List UInt8) :=
  [[], [194], [225], [241], [224], [237], [240], [244], [255]]

private def probes : List (List UInt8) :=
  [[], [128], [128,128], [160,128], [128,128,128], [144,128,128]]

private def profile (p : List UInt8) :=
  probes.map fun t => decide ((p ++ t).foldl step 0 = 0)

private theorem separated : (prefixes.map profile).Nodup := by decide

/-- Every exact total deterministic recognizer reaches nine distinct states,
even if its internal state type is infinite. -/
theorem distinguishable {S : Type} (init : S) (δ : S → UInt8 → S) (accept : S → Prop)
    (exactly : ∀ xs : List UInt8, accept (xs.foldl δ init) ↔ Valid xs) :
    (prefixes.map (fun p => p.foldl δ init)).Nodup := by
  apply List.Pairwise.map _ _ (List.pairwise_map.mp separated)
  intro p q diff eq
  apply diff
  unfold profile
  apply List.map_congr_left
  intro t _
  apply decide_eq_decide.mpr
  rw [correct, correct, ← exactly, ← exactly, List.foldl_append, List.foldl_append, eq]

/-- State count includes the rejecting sink. -/
theorem minimum (n : Nat) :
    (∃ (init : Fin n) (δ : Fin n → UInt8 → Fin n) (accept : Fin n → Prop),
      ∀ xs : List UInt8, accept (xs.foldl δ init) ↔ Valid xs) → 9 ≤ n := by
  rintro ⟨init, δ, accept, h⟩
  have sub : prefixes.map (fun p => p.foldl δ init) ⊆ List.finRange n := by simp [List.subset_def]
  have bound := (distinguishable init δ accept h).length_le_of_subset sub
  simpa [prefixes] using bound

end FormLang.Utf8.State
