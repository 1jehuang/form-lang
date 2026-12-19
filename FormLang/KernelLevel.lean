import FormLang.KernelLevelPool

/-!
# Symbolic Sort operands in `bootstrap/term.form`

`run` consumes exactly one extended Sort segment, including the terminating
`(0,1063)`. It operates on *numeric* stack entries and an append-only pool.
`parse` builds the underlying expression without using these representations.
`run_sound` relates successful evaluation to this syntax, and `conversion_iff`
compares the actual returned scalars across runs. This is a block model, not
an instruction-execution theorem or a proof about the source elaborator.
-/
namespace FormLang.KernelLevel

open Stage2.TermKernel

abbrev Pair := Nat × Nat
abbrev Wire := List Pair

private inductive Op where
  | lit (n : Fin 32)
  | param (i : Param)
  | succ
  | join (kind : Join)

/-- Interior of `level_step`. A terminator here is an interruption, just
like an unrelated term action. `run` handles the final pair separately. -/
private def decode (pair : Pair) : Option Op :=
  let arg := pair.2
  if pair.1 ≠ 0 then none
  else if h : arg < 1024 then none
  else if h' : arg < 1056 then some (.lit ⟨arg - 1024, by omega⟩)
  else if h'' : arg < 1060 then some (.param ⟨arg - 1056, by omega⟩)
  else if arg = 1060 then some .succ
  else if arg = 1061 then some (.join .max)
  else if arg = 1062 then some (.join .imax)
  else none

private def syntaxOp (xs : List Expr) : Op → Option (List Expr)
  | .lit n => some (.lit n.val :: xs)
  | .param i => some (.param i :: xs)
  | .succ => match xs with
    | x :: rest => some (.succ x :: rest)
    | _ => none
  | .join op => match xs with
    | y :: x :: rest => some (.join op x y :: rest)
    | _ => none

private def syntaxStep (xs : List Expr) (w : Pair) := (decode w).bind (syntaxOp xs)

def parse (wire : Wire) : Option Expr :=
  if wire.getLast? = some (0, 1063) then
    match wire.dropLast.foldlM syntaxStep [] with
    | some [x] => some x
    | _ => none
  else none

/-- `level_keep` after popping the operands. Head of the list is top. -/
private def push (s : List Nat) (result : Pool × Nat) : Option (Pool × List Nat) :=
  if s.length < 64 then some (result.1, result.2 :: s) else none

private def numericOp (pool : Pool) (s : List Nat) : Op → Option (Pool × List Nat)
  | .lit n => push s (pool, n.val)
  | .param i => (intern pool (.param i)).bind (push s)
  | .succ => match s with
    | p :: rest => (increment pool p).bind (push rest)
    | _ => none
  | .join op => match s with
    | b :: a :: rest => (combine pool op a b).bind (push rest)
    | _ => none

private def numericStep (st : Pool × List Nat) (w : Pair) :=
  (decode w).bind (numericOp st.1 st.2)

/-- Successful `level_sort` returns both the term's level (`a`) and its
inferred type's level (`arg`). Count the final pair against `[9910]`. -/
def run (pool : Pool) (wire : Wire) : Option (Pool × Nat × Nat) :=
  if wire.length ≤ 256 ∧ wire.getLast? = some (0, 1063) then
    (wire.dropLast.foldlM numericStep (pool, [])).bind fun st =>
      match st.2 with
      | [a] => (increment st.1 a).map fun out => (out.1, a, out.2)
      | _ => none
  else none

variable {P Q R : Pool} {a b c d n : Nat} {x y : Expr} {s t : List Nat} {xs : List Expr}
  {wire more : Wire}

/-- Bound the stored coefficients, *not* the eventual assignment. -/
def Bounded (x : Expr) (n : Nat) : Prop := ∀ m, (x.norm.row m).base ≤ n

theorem Bounded.word (h : Bounded x n) (q : Fin 80) : x.norm.word q ≤ n := by
  unfold Table.word
  dsimp only
  split
  · apply h
  · exact Nat.le_trans ((x.spec _ (fun _ => 0)).tight _) (h _)

theorem Bounded.mono {k : Nat} (h : Bounded x n) (le : n ≤ k) : Bounded x k :=
  fun m => Nat.le_trans (h m) le

theorem Bounded.succ (h : Bounded x n) : Bounded (.succ x) (n + 1) :=
  fun m => Nat.succ_le_succ (h m)

theorem Bounded.join (op : Join) (hx : Bounded x n) (hy : Bounded y n) :
    Bounded (.join op x y) n := by
  intro m
  simp only [Expr.norm, Table.join, Row.join]
  split
  · exact Nat.zero_le _
  · exact Nat.max_le.mpr ⟨hx m, hy m⟩

/-- After `n` pairs each result used at least one pair to push an atom
of size ≤31. Each further pair can add at most one. -/
private inductive Stack (pool : Pool) (n : Nat) : List Nat → List Expr → Prop where
  | nil : Stack pool n [] []
  | cons {p x s xs} : Ref pool p x → Bounded x (30 + n) → Stack pool n s xs →
      Stack pool n (p :: s) (x :: xs)

private theorem Stack.advance (h : Stack P n s xs) (growth : Grows P Q) :
    Stack Q (n + 1) s xs := by
  induction h with
  | nil => exact .nil
  | cons ref cap _ ih => exact .cons (ref.keep growth) (cap.mono (Nat.le_succ _)) ih

private theorem pushed {result : Option (Pool × Nat)}
    (h : result.bind (push s) = some (Q, t)) : ∃ p, result = some (Q, p) ∧ t = p :: s := by
  obtain ⟨⟨_, p⟩, eq, kept⟩ := Option.bind_eq_some_iff.mp h
  unfold push at kept
  split at kept
  · cases kept
    exact ⟨p, eq, rfl⟩
  · contradiction

private theorem op_spec (ok : Valid P) (stack : Stack P n s xs) (size : n < 255) {op : Op}
    (ran : numericOp P s op = some (Q, t)) :
    Grows P Q ∧ ∃ ys, syntaxOp xs op = some ys ∧ Stack Q (n + 1) t ys := by
  cases op with
  | lit k =>
    simp only [numericOp, push] at ran
    split at ran
    · cases ran
      refine ⟨ok.refl, .lit k.val :: xs, rfl, .cons (.imm (by omega) rfl) ?_
        (stack.advance ok.refl)⟩
      intro m
      change k.val ≤ 30 + (n + 1)
      omega
    · contradiction
  | param i =>
    obtain ⟨p, hit, rfl⟩ := pushed (result := intern P (.param i)) (s := s) ran
    obtain ⟨grow, ref⟩ := intern_spec (x := .param i) ok (Table.live_param i) hit
    refine ⟨grow, .param i :: xs, rfl, .cons ref ?_ (stack.advance grow)⟩
    intro m
    change bit m i ≤ 30 + (n + 1)
    unfold bit
    omega
  | succ =>
    cases stack with
    | nil => contradiction
    | @cons p x rest ys ref cap tail =>
      obtain ⟨q, inc, rfl⟩ := pushed (result := increment P p) (s := rest) ran
      have fits : (x.norm.row 15).base + 1 < 16760144 := by have := cap 15; omega
      obtain ⟨grow, result⟩ := increment_spec ok ref fits inc
      exact ⟨grow, .succ x :: ys, rfl, .cons result cap.succ (tail.advance grow)⟩
  | join kind =>
    cases stack with
    | nil => contradiction
    | @cons b y _ _ rb cb tail =>
      cases tail with
      | nil => contradiction
      | @cons a x rest ys ra ca tail =>
        obtain ⟨p, call, rfl⟩ := pushed (result := combine P kind a b) (s := rest) ran
        obtain ⟨grow, result⟩ := combine_spec ok ra rb call
        exact ⟨grow, .join kind x y :: ys, rfl,
          .cons result ((Bounded.join kind ca cb).mono (Nat.le_succ _)) (tail.advance grow)⟩

private theorem body_spec (ok : Valid P) (stack : Stack P n s xs) (size : n + wire.length ≤ 255)
    (ran : wire.foldlM numericStep (P, s) = some (Q, t)) :
    Grows P Q ∧ ∃ ys, wire.foldlM syntaxStep xs = some ys ∧ Stack Q (n + wire.length) t ys := by
  induction wire generalizing P s xs n with
  | nil =>
    cases ran
    exact ⟨ok.refl, xs, rfl, stack⟩
  | cons w wire ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨⟨R, mid⟩, step, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨op, code, call⟩ := Option.bind_eq_some_iff.mp step
    simp only [List.length_cons] at size
    obtain ⟨grow, ys, parsed, next⟩ := op_spec ok stack (by omega) (op := op) call
    obtain ⟨growth, zs, done, final⟩ := ih grow.ok next (by omega) rest
    refine ⟨grow.trans growth, zs, ?_, ?_⟩
    · rw [List.foldlM_cons]
      exact Option.bind_eq_some_iff.mpr ⟨ys, by simp [syntaxStep, code, parsed], done⟩
    · rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]

/-- The two scalar fields passed to the ordinary sort interner. -/
structure Emitted (pool : Pool) (wire : Wire) (a b : Nat) (x : Expr) : Prop where
  parsed : parse wire = some x
  term : Ref pool a x
  inferred : Ref pool b (.succ x)
  bound : Bounded x 285

theorem Emitted.formation (h : Emitted P wire a b x) (ρ : Env) (Γ : List Term) :
    Sorted P b ρ Γ (.sort (x.eval ρ)) :=
  ⟨.succ x, h.inferred, Typing.sort⟩

/-- Every stored coefficient of the emitted levels fits easily in a word.
The bound does not restrict `x.eval ρ`, which can be unbounded. -/
theorem Emitted.words (h : Emitted P wire a b x) (q : Fin 80) :
    x.norm.word q ≤ 285 ∧ (Expr.succ x).norm.word q ≤ 286 :=
  ⟨h.bound.word q, h.bound.succ.word q⟩

/-- Success constructs both represented levels and preserves every older
reference. In particular the immediate successor never carries into the
symbolic address range. The initial pool can be empty (`valid_empty`). -/
theorem run_sound (ok : Valid P) (ran : run P wire = some (Q, a, b)) :
    Grows P Q ∧ ∃ x, Emitted Q wire a b x := by
  unfold run at ran
  split at ran
  · next header =>
      obtain ⟨⟨M, stack⟩, body, finish⟩ := Option.bind_eq_some_iff.mp ran
      have size : 0 + wire.dropLast.length ≤ 255 := by rw [List.length_dropLast]; omega
      obtain ⟨grow, ys, parsed, rep⟩ := body_spec ok .nil size body
      dsimp only at finish
      split at finish
      · obtain ⟨⟨_, _⟩, inc, eq⟩ := Option.map_eq_some_iff.mp finish
        cases eq
        cases rep with
        | @cons _ x _ _ ref bound tail =>
          cases tail
          have small : Bounded x 285 := bound.mono (by omega)
          have fits : (x.norm.row 15).base + 1 < 16760144 := by have := small 15; omega
          obtain ⟨growth, inferred⟩ := increment_spec grow.ok ref fits inc
          exact ⟨grow.trans growth, x, by simp [parse, header.2, parsed],
            ref.keep growth, inferred, small⟩
      · contradiction
  · contradiction

/-- Two successful Sort runs in a shared frame. Compare their levels, or
compare the first as a target with the type inferred for the second. -/
theorem conversion_iff (ok : Valid P) (first : run P wire = some (Q, a, b))
    (second : run Q more = some (R, c, d)) :
    ∃ x y, parse wire = some x ∧ parse more = some y ∧
      (a = c ↔ ∀ ρ, x.eval ρ = y.eval ρ) ∧ (a = d ↔ ∀ ρ, x.eval ρ = y.eval ρ + 1) := by
  obtain ⟨grow, x, left⟩ := run_sound ok first
  obtain ⟨growth, y, right⟩ := run_sound grow.ok second
  have target := left.term.keep growth
  exact ⟨x, y, left.parsed, right.parsed, Ref.eq_iff growth.ok target right.term,
    Ref.eq_iff growth.ok target right.inferred⟩

/-- The symbolic conversion in the replay contrast holds in this checker
for arbitrary operands, including a right operand that vanishes on some rows. -/
theorem nested_imax (u v w : Expr) :
    ∀ q, (Expr.join .imax u (.join .imax v w)).norm.word q =
      (Expr.join .imax (.join .max u v) w).norm.word q := by
  apply (Expr.words_eq_iff _ _).mpr
  intro ρ
  by_cases h : w.eval ρ = 0
  · simp [Expr.eval, Join.eval, piLevel, h]
  · have nz : max (v.eval ρ) (w.eval ρ) ≠ 0 := by omega
    simp [Expr.eval, Join.eval, piLevel, h, nz, Nat.max_assoc]

-- A symbolic argument does not force a symbolic result: imax(u,0) = 0.
example : run [] [(0,1056), (0,1024), (0,1062), (0,1063)] =
    some ([.param 0], 0, 1) := rfl

-- Interruptions, a spurious second level and an unfinished run fail closed.
example : run [] [(0,1024), (1,1), (0,1063)] = none := rfl
example : run [] [(0,1024), (0,1025), (0,1063)] = none := rfl
example : run [] [(0,1056)] = none := rfl

end FormLang.KernelLevel
