import FormLang.Stage2.TermOpenAlgebraOrder
import FormLang.Stage2.TermOpenAlgebraOrderSpine

/-!
# Primality relative to finite covers of neutral spines

If no leaf of a cover dominates the source spine, every leaf can be excluded
by a finite request list and a lower bound for a fresh slot. Both exclusions
remain valid when the list grows and the bound is increased. Combining the
lists and bounds thus excludes the whole join with a single source token.
This argument does not assume that an arbitrary realizer is a finite cover.
-/
namespace FormLang.Stage2.TermKernel.TermOpenOrder

universe u
variable {T : Type u}

private theorem spine_of_get {xs ys : List (D T)} (len : xs.length = ys.length)
    (le : ∀ n (hx : n < xs.length) (hy : n < ys.length), xs[n] ≤ ys[n]) : SpineLE xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => nomatch len
  | cons x xs ih =>
    cases ys with
    | nil => nomatch len
    | cons y ys =>
      exact .cons (le 0 (Nat.succ_pos _) (Nat.succ_pos _))
        (ih (Nat.succ.inj len) fun n hx hy => le (n+1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))

private def Excludes (i : T) (xs : List (D T)) (y : D T) : Prop :=
  ∃ b rs, Valid xs rs ∧ ∀ {m ss}, xs.length ≤ m → b ≤ m → rs ⊆ ss →
    ¬ y.has (query i xs.length m ss)

/-- The empty payload suffices for a wrong head or length. Otherwise a
single missing slot observation excludes this leaf. -/
private theorem excludes_leaf {i j : T} {xs ys : List (D T)}
    (bad : i = j → SpineLE xs ys → False) : Excludes i xs (ys.foldl app (atom j)) := by
  apply Classical.byContradiction
  intro no
  have e : i = j ∧ xs.length = ys.length := by
    apply Classical.byContradiction
    intro wrong
    refine no ⟨ys.length, [], (fun _ h => nomatch h), ?_⟩
    intro m ss hn hm _ hit
    have read := query_reads hn hm hit
    exact wrong ⟨read.1, read.2.1⟩
  apply bad e.1
  apply spine_of_get e.2
  intro n hx hy t ht
  apply Classical.byContradiction
  intro missing
  refine no ⟨ys.length, [(n,t)], ?_, ?_⟩
  · intro r hr
    cases List.mem_singleton.mp hr
    exact ⟨hx, ht⟩
  · intro m ss hn hm sub hit
    exact missing ((query_reads hn hm hit).2.2 (n,t) (sub (.head _)) hy)

private theorem excludes_cover {P : T → List (D T) → Prop} {i : T} {xs : List (D T)} {y : D T}
    (cover : Cover app join atom P y) (bad : ¬ ∃ ys, P i ys ∧ SpineLE xs ys) : Excludes i xs y := by
  induction cover with
  | head hp =>
    apply excludes_leaf
    intro eq le
    cases eq
    exact bad ⟨_, hp, le⟩
  | join _ _ il ir =>
    obtain ⟨b, rs, ok, left⟩ := il
    obtain ⟨c, ss, good, right⟩ := ir
    refine ⟨max b c, rs ++ ss, ?_, ?_⟩
    · intro r hr
      exact (List.mem_append.mp hr).elim (ok r) (good r)
    · intro m qs hn hm sub hit
      exact Or.elim hit
        (left hn (Nat.le_trans (Nat.le_max_left ..) hm) (fun _ h => sub (List.mem_append.mpr (.inl h))))
        (right hn (Nat.le_trans (Nat.le_max_right ..) hm) (fun _ h => sub (List.mem_append.mpr (.inr h))))

theorem spine_prime {P : T → List (D T) → Prop} {i : T} {xs : List (D T)} {y : D T}
    (cover : Cover app join atom P y) (le : xs.foldl app (atom i) ≤ y) :
    ∃ ys, P i ys ∧ SpineLE xs ys := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b, rs, ok, deny⟩ := excludes_cover cover bad
  have hm := Nat.le_max_left xs.length b
  exact deny hm (Nat.le_max_right ..) (fun _ h => h) (le (query_hit hm ok))

private theorem reflect_spine {i j : T} {xs ys : List (D T)}
    (le : xs.foldl app (atom i) ≤ ys.foldl app (atom j)) : i = j ∧ SpineLE xs ys := by
  obtain ⟨zs, ⟨hi, rfl⟩, h⟩ := spine_prime (P := fun k ws => k = j ∧ ws = ys)
    (.head ⟨rfl, rfl⟩) le
  exact ⟨hi, h⟩

private theorem spine_antisymm {xs ys : List (D T)} (h : SpineLE xs ys) (k : SpineLE ys xs) :
    xs = ys := by
  induction h with
  | nil => rfl
  | @cons x y xs ys xy _ ih =>
    cases k with
    | cons yx rest =>
      have eq : x = y := D.ext fun _ => ⟨fun hx => xy hx, fun hy => yx hy⟩
      rw [eq, ih rest]

theorem spine_inj {i j : T} {xs ys : List (D T)}
    (h : xs.foldl app (atom i) = ys.foldl app (atom j)) : i = j ∧ xs = ys := by
  have forward : xs.foldl app (atom i) ≤ ys.foldl app (atom j) := by rw [h]; exact fun hx => hx
  have back : ys.foldl app (atom j) ≤ xs.foldl app (atom i) := by rw [h]; exact fun hx => hx
  obtain ⟨eq, le⟩ := reflect_spine forward
  exact ⟨eq, spine_antisymm le (reflect_spine back).2⟩

/-- The same-universe ordered witness. Labels need not be countable. -/
def algebra (T : Type u) : NeutralOrder (D T) T where
  app := app
  K := K
  S := S
  appK := appK
  appS := appS
  extensional := extensional
  atom := atom
  spine_inj := spine_inj
  refl _ := fun h => h
  trans h k := fun hx => k (h hx)
  app_mono := app_mono
  join := join
  le_join_left _ _ := fun h => .inl h
  le_join_right _ _ := fun h => .inr h
  app_join := app_join
  spine_prime := spine_prime

end FormLang.Stage2.TermKernel.TermOpenOrder

namespace FormLang.Stage2.TermKernel

universe u

theorem exists_neutralOrder (T : Type u) :
    ∃ (R : Type u) (_ : LE R), Nonempty (NeutralOrder R T) :=
  ⟨TermOpenOrder.D T, inferInstance, ⟨TermOpenOrder.algebra T⟩⟩

end FormLang.Stage2.TermKernel
