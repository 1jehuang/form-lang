import FormLang.Stage2.TermAlgebraCombinators

/-!
# Reading arbitrary argument spines in `TermAlgebra.D`

A token supplies a finite sequence of future inputs, padded with empty inputs
at its terminal atom. Use color zero for a permanent head marker. Each other
reserved color `(n,i)` asks whether input `n` applied to input `i` produces
atom zero. The inputs include both the already applied spine and the future
inputs. This is a finite observation, even if the earlier arguments themselves
mention the head being defined.

At the first unused position, the observer can supply a continuation testing
any observation of any earlier argument. The same position distinguishes a
longer spine from a shorter one: the former sees the continuation, the latter
sees only empty padding. In particular, even supplying an empty argument is
observable.
-/
namespace FormLang.Stage2.TermKernel.TermOpenSpine
open TermAlgebra

/-- Atoms leave no further input requirements, so following `result` past
an atom just supplies more empty points. -/
private def arg : List D → Token → Nat → D
  | [], t, 0 => .point t.args
  | [], t, n+1 => arg [] t.result n
  | x :: _, _, 0 => x
  | _ :: xs, t, n+1 => arg xs t n

private theorem arg_mono {s t : Token} (h : s.Entails t) (xs : List D) (n : Nat) :
    arg xs s n ≤ arg xs t n := by
  induction n generalizing xs s t with
  | zero =>
    cases xs with
    | nil =>
      have cover : (D.point t.args).Covers s.args := h.view.1
      intro u hs
      exact cover.le hs
    | cons => exact fun hx => hx
  | succ n ih =>
    cases xs with
    | nil => exact ih h.view.2 []
    | cons _ xs => exact ih h xs

private theorem arg_arr (xs : List D) (a : List Token) (t : Token) (n : Nat) :
    arg xs (.arr a t) n = arg (xs ++ [.point a]) t n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons _ xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

private theorem arg_continuous (xs : List D) (t : Token) (n : Nat) :
    Continuous (fun x => arg (xs ++ [x]) t n) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => exact .id
    | succ n => exact .const (arg [] t n)
  | cons y xs ih =>
    cases n with
    | zero => exact .const y
    | succ n => exact ih n

private theorem probe_continuous (xs : List D) (t : Token) (n i : Nat) :
    Continuous (fun x => app (arg (xs ++ [x]) t n) (arg (xs ++ [x]) t i)) :=
  .app (arg_continuous xs t n) (arg_continuous xs t i)

/-- Disjoint intervals beginning just after successive squares. -/
private def tag (n i : Nat) := (n+i) * (n+i) + i + 1

private theorem tag_lt {n i m j : Nat} (h : n+i < m+j) : tag n i < tag m j := by
  have hs : (n+i).succ * (n+i).succ ≤ (m+j) * (m+j) := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at hs
  unfold tag
  omega

private theorem tag_inj {n i m j : Nat} (h : tag n i = tag m j) : n = m ∧ i = j := by
  have s : n+i = m+j := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => (Nat.ne_of_lt (tag_lt lt)) h.symm)
    (Nat.le_of_not_gt fun lt => (Nat.ne_of_lt (tag_lt lt)) h)
  unfold tag at h
  rw [s] at h
  omega

private def state (p : Prop) (xs : List D) : D where
  has t := (t.color = 0 ∧ p) ∨ ∃ n i, t.color = tag n i ∧
    (app (arg xs t n) (arg xs t i)).has (.atom 0)
  closed h obs := by
    rcases obs with ⟨hc, hp⟩ | ⟨n, i, hc, a, hf, hx⟩
    · exact .inl ⟨h.color_eq.symm.trans hc, hp⟩
    · exact .inr ⟨n, i, h.color_eq.symm.trans hc, a,
        arg_mono h xs n hf, hx.mono (arg_mono h xs i)⟩

/-- Moving a future input onto the spine is exactly application. The reverse
inclusion uses finite support in the newly supplied argument. -/
private theorem app_state (p : Prop) (xs : List D) (x : D) :
    app (state p xs) x = state p (xs ++ [x]) := by
  apply D.ext
  intro t
  constructor
  · rintro ⟨a, h, ha⟩
    rcases h with mark | ⟨n, i, hc, hit⟩
    · exact .inl mark
    · rw [arg_arr, arg_arr] at hit
      exact .inr ⟨n, i, hc, (probe_continuous xs t n i).mono ha.le hit⟩
  · rintro (mark | ⟨n, i, hc, hit⟩)
    · exact ⟨[], .inl mark, fun _ h => nomatch h⟩
    · obtain ⟨a, ha, force⟩ := probe_continuous xs t n i x _ hit
      refine ⟨a, .inr ⟨n, i, hc, ?_⟩, ha⟩
      rw [arg_arr, arg_arr]
      exact force _ (D.covers_point a)

private theorem foldl_state (p : Prop) (xs ys : List D) :
    ys.foldl app (state p xs) = state p (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => rw [List.foldl_nil, List.append_nil]
  | cons y ys ih =>
    rw [List.foldl_cons, app_state, ih, List.append_assoc]
    rfl

private theorem marker (p : Prop) (xs : List D) : (state p xs).has (.atom 0) ↔ p := by
  constructor
  · rintro (⟨_, hp⟩ | ⟨_, _, hc, _⟩)
    · exact hp
    · exact False.elim (Nat.succ_ne_zero _ hc.symm)
  · exact fun hp => .inl ⟨rfl, hp⟩

private theorem probe (p : Prop) (xs : List D) (t : Token) (n i : Nat)
    (c : t.color = tag n i) :
    (state p xs).has t ↔ (app (arg xs t n) (arg xs t i)).has (.atom 0) := by
  constructor
  · rintro (⟨hc, _⟩ | ⟨m, j, hc, hit⟩)
    · exact False.elim (Nat.succ_ne_zero _ (c.symm.trans hc))
    · obtain ⟨rfl, rfl⟩ := tag_inj (c.symm.trans hc)
      exact hit
  · exact fun hit => .inr ⟨n, i, c, hit⟩

private theorem arg_end (xs : List D) (t : Token) : arg xs t xs.length = .point t.args := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem arg_late (xs : List D) (a : List Token) (c n : Nat) (h : xs.length < n) :
    arg xs (.arr a (.atom c)) n = .point [] := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      change arg [] (.atom c) n = .point []
      clear h
      induction n with
      | zero => rfl
      | succ _ ih => exact ih
  | cons _ _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ h)

/-- If `ys` were longer, its next input could be a constant observer where
`xs` would already see only empty padding. -/
private theorem length_le {p q : Prop} {xs ys : List D} (h : state p xs = state q ys) :
    ys.length ≤ xs.length := by
  apply Nat.le_of_not_gt
  intro lt
  let t := Token.arr [.atom 0] (.atom (tag ys.length 0))
  have hit : (state q ys).has t := by
    rw [probe q ys t ys.length 0 rfl, arg_end]
    exact ⟨[], ⟨.atom 0, .head _, .expand⟩, fun _ h => nomatch h⟩
  rw [← h, probe p xs t ys.length 0 rfl, arg_late xs _ _ _ lt] at hit
  obtain ⟨_, ⟨_, impossible, _⟩, _⟩ := hit
  nomatch impossible

private theorem arg_get (xs : List D) (t : Token) (i : Nat) (h : i < xs.length) :
    arg xs t i = xs[i] := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

private theorem test_token (s : Token) (x : D) :
    (app (.point [.arr [s] (.atom 0)]) x).has (.atom 0) ↔ x.has s := by
  constructor
  · rintro ⟨a, ⟨u, hu, ent⟩, ha⟩
    cases List.mem_singleton.mp hu
    obtain ⟨v, hv, vs⟩ := ent.view.1 s (.head _)
    exact x.closed vs (ha v hv)
  · intro hs
    refine ⟨[s], ⟨_, .head _, .refl⟩, ?_⟩
    intro u hu
    cases List.mem_singleton.mp hu
    exact hs

private def query (n i : Nat) (s : Token) : Token :=
  .arr [.arr [s] (.atom 0)] (.atom (tag n i))

private theorem read_arg (p : Prop) (xs : List D) (i : Nat) (hi : i < xs.length) (s : Token) :
    (state p xs).has (query xs.length i s) ↔ xs[i].has s := by
  rw [probe p xs _ xs.length i rfl, arg_end, arg_get xs _ i hi]
  exact test_token s _

/-- A neutral head with a persistent propositional marker. -/
def head (p : Prop) : D := state p []

/-- Injectivity holds for arbitrary argument lists in the entire domain. -/
theorem foldl_inj {p q : Prop} {xs ys : List D}
    (h : xs.foldl app (head p) = ys.foldl app (head q)) : (p ↔ q) ∧ xs = ys := by
  unfold head at h
  rw [foldl_state, foldl_state, List.nil_append, List.nil_append] at h
  constructor
  · rw [← marker p xs, ← marker q ys, h]
  · have len := Nat.le_antisymm (length_le h.symm) (length_le h)
    apply List.ext_getElem len
    intro i hi hj
    apply D.ext
    intro s
    rw [← read_arg p xs i hi s, ← read_arg q ys i hj s, h, len]

end FormLang.Stage2.TermKernel.TermOpenSpine
