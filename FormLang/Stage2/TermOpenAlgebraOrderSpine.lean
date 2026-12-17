import FormLang.Stage2.TermOpenAlgebraOrderDomain

/-!
# One observation for a finite family of slot tests

Each terminal mark requests a finite set of observations across the argument
positions. A token also specifies a future sequence of finite inputs, padded
with empty inputs at its mark. A neutral state checks the requests against the
concatenation of its actual arguments and those future inputs.

To check the length as well, reserve position `m` beyond all the actual slots
being compared. Supply exactly one nonempty future input, at offset `m - n`.
The request for its mark at position `m` succeeds precisely for spines of
length `n`. It is checked together with all the payload requests, not by a
separate observation that could be satisfied by another branch of a join.
-/
namespace FormLang.Stage2.TermKernel.TermOpenOrder

universe u
variable {T : Type u}

private def arg : List (D T) → Token T → Nat → D T
  | [], t, 0 => .point t.args
  | [], t, n+1 => arg [] t.result n
  | x :: _, _, 0 => x
  | _ :: xs, t, n+1 => arg xs t n

private theorem arg_mono {s t : Token T} (h : s.Entails t) (xs : List (D T)) (n : Nat) :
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
    | nil => exact ih h.view.2.1 []
    | cons _ xs => exact ih h xs

private theorem arg_arr (xs : List (D T)) (a : List (Token T)) (t : Token T) (n : Nat) :
    arg xs (.arr a t) n = arg (xs ++ [.point a]) t n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons _ xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

private theorem arg_continuous (xs : List (D T)) (t : Token T) (n : Nat) :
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

private def state (i : T) (xs : List (D T)) : D T where
  has t := ∃ rs, t.tip = .mark i rs ∧ ∀ r ∈ rs, (arg xs t r.1).has r.2
  closed h obs := by
    obtain ⟨rs, mark, seen⟩ := obs
    exact ⟨rs, h.view.2.2.symm.trans mark, fun r hr => arg_mono h xs r.1 (seen r hr)⟩

private theorem app_state (i : T) (xs : List (D T)) (x : D T) :
    app (state i xs) x = state i (xs ++ [x]) := by
  apply D.ext
  intro t
  constructor
  · rintro ⟨a, ⟨rs, mark, seen⟩, ha⟩
    refine ⟨rs, mark, ?_⟩
    intro r hr
    have h := seen r hr
    rw [arg_arr] at h
    exact (arg_continuous xs t r.1).mono ha.le h
  · rintro ⟨rs, mark, seen⟩
    have all := supported_all (P := fun r : Nat × Token T =>
        fun y => (arg (xs ++ [y]) t r.1).has r.2)
      (fun r => arg_continuous xs t r.1 r.2) rs
    obtain ⟨a, ha, force⟩ := all x seen
    refine ⟨a, ⟨rs, mark, ?_⟩, ha⟩
    intro r hr
    rw [arg_arr]
    exact force _ (D.covers_point a) r hr

def atom (i : T) : D T := state i []

private theorem foldl_state (i : T) (xs ys : List (D T)) :
    ys.foldl app (state i xs) = state i (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => rw [List.foldl_nil, List.append_nil]
  | cons y ys ih =>
    rw [List.foldl_cons, app_state, ih, List.append_assoc]
    rfl

private theorem arg_get (xs : List (D T)) (t : Token T) (n : Nat) (h : n < xs.length) :
    arg xs t n = xs[n] := by
  induction xs generalizing n with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons _ _ ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ h)

private theorem arg_future (xs : List (D T)) (t : Token T) (n : Nat) (h : xs.length ≤ n) :
    arg xs t n = arg [] t (n - xs.length) := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n =>
      rw [List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih n (Nat.le_of_succ_le_succ h)

private def pulse (i : T) (rs : List (Nat × Token T)) : Nat → Token T
  | 0 => .arr [.mark i []] (.mark i rs)
  | n+1 => .arr [] (pulse i rs n)

private theorem pulse_tip (i : T) (rs : List (Nat × Token T)) (n : Nat) :
    (pulse i rs n).tip = .mark i rs := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

private theorem arg_mark (i : T) (rs : List (Nat × Token T)) (k : Nat) :
    arg [] (.mark i rs) k = .point [] := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

private theorem pulse_at (i : T) (rs : List (Nat × Token T)) (d k : Nat) :
    (arg [] (pulse i rs d) k).has (.mark i []) ↔ k = d := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨fun _ => rfl, fun _ => ⟨_, .head _, .refl⟩⟩
    | succ k =>
      change (arg [] (.mark i rs) k).has (.mark i []) ↔ _
      rw [arg_mark]
      exact ⟨(fun ⟨_, h, _⟩ => nomatch h), fun h => nomatch h⟩
  | succ d ih =>
    cases k with
    | zero => exact ⟨(fun ⟨_, h, _⟩ => nomatch h), fun h => nomatch h⟩
    | succ k => exact (ih k).trans Nat.succ_inj.symm

/-- One token asks for the indicated label, arity and finite payload. -/
def query (i : T) (n m : Nat) (rs : List (Nat × Token T)) : Token T :=
  pulse i ((m, .mark i []) :: rs) (m - n)

/-- All the requests refer to actual arguments and hold there. -/
def Valid (xs : List (D T)) (rs : List (Nat × Token T)) : Prop :=
  ∀ r ∈ rs, ∃ h : r.1 < xs.length, xs[r.1].has r.2

theorem query_hit {i : T} {xs : List (D T)} {m : Nat} {rs : List (Nat × Token T)}
    (hm : xs.length ≤ m) (ok : Valid xs rs) :
    (xs.foldl app (atom i)).has (query i xs.length m rs) := by
  rw [atom, foldl_state, List.nil_append]
  refine ⟨_, pulse_tip .., ?_⟩
  intro r hr
  cases hr with
  | head =>
    rw [arg_future xs _ _ hm]
    exact (pulse_at ..).mpr rfl
  | tail _ hr =>
    obtain ⟨h, hit⟩ := ok r hr
    rw [arg_get xs _ _ h]
    exact hit

theorem query_reads {i j : T} {n m : Nat} {ys : List (D T)} {rs : List (Nat × Token T)}
    (hn : n ≤ m) (hm : ys.length ≤ m) (hit : (ys.foldl app (atom j)).has (query i n m rs)) :
    i = j ∧ n = ys.length ∧ ∀ r ∈ rs, ∀ h : r.1 < ys.length, ys[r.1].has r.2 := by
  rw [atom, foldl_state, List.nil_append] at hit
  obtain ⟨ss, mark, seen⟩ := hit
  rw [query, pulse_tip] at mark
  obtain ⟨e, rfl⟩ := Token.mark.inj mark
  refine ⟨e, ?_, ?_⟩
  · have hp := seen _ (.head _)
    rw [arg_future ys _ _ hm] at hp
    have eq := (pulse_at ..).mp hp
    omega
  · intro r hr h
    have obs := seen r (.tail _ hr)
    rw [arg_get ys _ _ h] at obs
    exact obs

private def selectTip (x : D T) (p : Token T → Prop) : D T where
  has t := p t.tip ∧ x.has t
  closed h seen := ⟨h.view.2.2 ▸ seen.1, x.closed h seen.2⟩

/-- The restriction to covers of neutral spines is essential. For arbitrary
realizers, split a spine into its empty-request mark and all other marks.
Both parts are proper, even for the empty spine. -/
theorem spine_split (i : T) (xs : List (D T)) :
    ∃ f g, xs.foldl app (atom i) = join f g ∧
      ¬ xs.foldl app (atom i) ≤ f ∧ ¬ xs.foldl app (atom i) ≤ g := by
  let x := xs.foldl app (atom i)
  refine ⟨selectTip x (· = .mark i []), selectTip x (· ≠ .mark i []), ?_, ?_, ?_⟩
  · apply D.ext
    intro t
    constructor
    · intro ht
      by_cases h : t.tip = .mark i []
      · exact .inl ⟨h, ht⟩
      · exact .inr ⟨h, ht⟩
    · rintro (⟨_, ht⟩ | ⟨_, ht⟩) <;> exact ht
  · intro le
    have hit : x.has (query i xs.length xs.length []) :=
      query_hit (Nat.le_refl _) (fun _ h => nomatch h)
    have eq := (le hit).1
    rw [query, pulse_tip] at eq
    nomatch (Token.mark.inj eq).2
  · intro le
    have hit : (xs.foldl app (atom i)).has (.mark i []) := by
      rw [atom, foldl_state, List.nil_append]
      exact ⟨[], rfl, fun _ h => nomatch h⟩
    exact (le hit).1 rfl

end FormLang.Stage2.TermKernel.TermOpenOrder
