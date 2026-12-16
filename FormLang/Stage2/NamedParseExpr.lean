import FormLang.Stage2.NamedParseNames

/-!
# Named scalar expression and statement parsing

The spelling of a resolved expression is independent of the parser. In
particular `.bin` is left associative, a load needs both brackets, and a
register spells its *own* declaration. We prove the parser is an exact
inverse on token rows, with no leftover tokens. Scratch and depth tests
are performed by `NamedScalar.lower` after parsing, not elided.
-/
namespace FormLang.Stage2.NamedParse
open NamedScalar

private def operator : Op → Token
  | .add => .sym 43
  | .sub => .sym 45

/-- All punctuation is ASCII. A literal token already has a numeric value,
so the byte-level contract still allows e.g. `0007`. -/
def expression (ns : Names) {b : Bool} : Expr ns.length b → Row
  | .reg i => [.name (ns.get i)]
  | .lit k => [.lit k.val]
  | .load addr => .sym 91 :: (expression ns addr ++ [.sym 93])
  | .bin x op y => expression ns x ++ operator op :: expression ns y

private def lhs {n} : Line n → Expr n true
  | .assign d _ => .reg d
  | .store a _ => .load a

private def rhs {n} : Line n → Expr n true
  | .assign _ e | .store _ e => e

def statement (ns : Names) (l : Line ns.length) : Row :=
  expression ns (lhs l) ++ .sym 61 :: expression ns (rhs l)

theorem statement_assign (ns : Names) (d : Fin ns.length) (e : Expr ns.length true) :
    statement ns (.assign d e) = .name (ns.get d) :: .sym 61 :: expression ns e := rfl

theorem statement_store (ns : Names) (a e : Expr ns.length true) :
    statement ns (.store a e) =
      .sym 91 :: (expression ns a ++ .sym 93 :: .sym 61 :: expression ns e) := by
  simp [statement, lhs, rhs, expression]

/-! `atom`, `operator`, `combine`, `open`. A stack entry records what to
do with the completed load. Slots are assigned later by `Expr.expand`. -/

private inductive Frame (n : Nat) where
  | first
  | more (lhs : Expr n true) (op : Op)

private inductive Cursor (n : Nat) where
  | atom (stack : List (Frame n)) (pending : Frame n)
  | result (stack : List (Frame n)) (lhs : Expr n true)

private def promote {n} : Expr n false → Expr n true
  | .reg r => .reg r
  | .lit k => .lit k
  | .load a => .load a

private def combine {n} (f : Frame n) (rhs : Expr n false) : Expr n true :=
  match f with
  | .first => promote rhs
  | .more x op => .bin x op rhs

private def step (ns : Names) : Cursor ns.length → Token → Option (Cursor ns.length)
  | .atom st f, .name x => (resolve ns x).map fun i => .result st (combine f (.reg i))
  | .atom st f, .lit v =>
    if h : v < 2^64 then some (.result st (combine f (.lit ⟨v, h⟩))) else none
  | .atom st f, .sym 91 => some (.atom (f :: st) .first)
  | .result st x, .sym 43 => some (.atom st (.more x .add))
  | .result st x, .sym 45 => some (.atom st (.more x .sub))
  | .result (f :: st) x, .sym 93 => some (.result st (combine f (.load x)))
  | _, _ => none

private def loop (ns : Names) (cur : Cursor ns.length) : Row → Option (Expr ns.length true)
  | [] => match cur with
    | .result [] e => some e
    | _ => none
  | t :: ts => (step ns cur t).bind fun next => loop ns next ts

def readExpr (ns : Names) : Row → Option (Expr ns.length true) := loop ns (.atom [] .first)

/-! ## Every successful step appends exactly its input byte token -/

private def pending (ns : Names) : Frame ns.length → Row
  | .first => []
  | .more x op => expression ns x ++ [operator op]

private def opened (ns : Names) : List (Frame ns.length) → Row
  | [] => []
  | f :: st => opened ns st ++ pending ns f ++ [.sym 91]

private def seen (ns : Names) : Cursor ns.length → Row
  | .atom st f => opened ns st ++ pending ns f
  | .result st x => opened ns st ++ expression ns x

private theorem combine_tokens (ns : Names) (f : Frame ns.length) (e : Expr ns.length false) :
    expression ns (combine f e) = pending ns f ++ expression ns e := by
  cases f with
  | first => cases e <;> rfl
  | more => simp [combine, pending, expression]

variable {ns : Names}

private theorem step_seen (unique : ns.Nodup) {s s' : Cursor ns.length} {t : Token}
    (ok : step ns s t = some s') : seen ns s' = seen ns s ++ [t] := by
  unfold step at ok
  split at ok
  · obtain ⟨i, hit, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [(resolve_iff unique _ _).mp hit]
    simp [seen, combine_tokens, expression]
  · split at ok
    · cases ok; simp [seen, combine_tokens, expression]
    · contradiction
  · cases ok; simp [seen, opened, pending]
  · cases ok; simp [seen, pending, operator]
  · cases ok; simp [seen, pending, operator]
  · cases ok; simp [seen, opened, combine_tokens, expression]
  · contradiction

private theorem loop_seen (unique : ns.Nodup) {s : Cursor ns.length} {ts : Row}
    {e : Expr ns.length true} (ok : loop ns s ts = some e) :
    expression ns e = seen ns s ++ ts := by
  induction ts generalizing s with
  | nil =>
    cases s with
    | atom => contradiction
    | result st x =>
      cases st with
      | nil => simp [loop] at ok; subst x; simp [seen, opened]
      | cons => contradiction
  | cons t ts ih =>
    rw [loop] at ok
    obtain ⟨s', next, rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih rest, step_seen unique next, List.append_assoc, List.singleton_append]

/-! ## Every spelling drives the parser to the specified result -/

/-- Only the first operand can be a whole expression. The right operand
of a pending binary operation must have the restricted atom index. -/
private inductive Fills {n : Nat} : Frame n → {b : Bool} → Expr n b → Expr n true → Prop where
  | first (x : Expr n true) : Fills .first x x
  | more (x : Expr n true) (op : Op) (y : Expr n false) : Fills (.more x op) y (.bin x op y)

private theorem loop_expression (unique : ns.Nodup) {b} (e : Expr ns.length b)
    {f : Frame ns.length} {out : Expr ns.length true} (fills : Fills f e out)
    (st : List (Frame ns.length)) (tail : Row) :
    loop ns (.atom st f) (expression ns e ++ tail) = loop ns (.result st out) tail := by
  induction e generalizing f out st tail with
  | reg i =>
    have hit := (resolve_iff unique _ i).mpr rfl
    rw [expression, List.singleton_append, loop, step, hit]
    cases fills <;> rfl
  | lit k =>
    rw [expression, List.singleton_append, loop, step, dite_eq_left k.isLt]
    cases fills <;> rfl
  | load a ih =>
    rw [expression, List.cons_append, List.append_assoc, List.singleton_append, loop, step,
      Option.bind_some, ih (.first a), loop, step]
    cases fills <;> rfl
  | bin x op y left right =>
    cases fills
    rw [expression, List.append_assoc, List.cons_append, left (.first x), loop]
    have advance : step ns (.result st x) (operator op) = some (.atom st (.more x op)) := by
      cases op <;> rfl
    rw [advance, Option.bind_some, right (.more x op y)]

theorem readExpr_iff (unique : ns.Nodup) (ts : Row) (e : Expr ns.length true) :
    readExpr ns ts = some e ↔ ts = expression ns e := by
  constructor
  · intro h
    unfold readExpr at h
    simpa only [seen, opened, pending, List.nil_append] using (loop_seen unique h).symm
  · rintro rfl
    have h := loop_expression unique e (.first e) [] []
    rw [List.append_nil, loop.eq_1] at h
    exact h

/-! ## Whole statements -/

def ExprToken (ns : Names) : Token → Prop
  | .name x => x ∈ ns
  | .lit v => v < 2^64
  | .sym c => c = 43 ∨ c = 45 ∨ c = 91 ∨ c = 93
  | .eol => False

theorem expression_tokens (ns : Names) {b} (e : Expr ns.length b) :
    ∀ t ∈ expression ns e, ExprToken ns t := by
  induction e with
  | reg i => exact List.forall_mem_singleton.mpr (List.get_mem _ _)
  | lit k => exact List.forall_mem_singleton.mpr k.isLt
  | load a ih =>
    rw [expression, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨.inr (.inr (.inl rfl)), ih, .inr (.inr (.inr rfl))⟩
  | bin x op y left right =>
    simp only [expression, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨left, by cases op <;> simp [operator, ExprToken], right⟩

private theorem no_equal (e : Expr ns.length true) : Token.sym 61 ∉ expression ns e := by
  intro h
  have bad := expression_tokens ns e _ h
  simp [ExprToken] at bad

theorem statement_tokens (ns : Names) (l : Line ns.length) :
    ∀ t ∈ statement ns l, t = .sym 61 ∨ ExprToken ns t := by
  rw [statement, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨fun t ht => .inr (expression_tokens ns _ t ht), .inl rfl,
    fun t ht => .inr (expression_tokens ns _ t ht)⟩

private def target {n} : Expr n true → Expr n true → Option (Line n)
  | .reg d, e => some (.assign d e)
  | .load a, e => some (.store a e)
  | _, _ => none

private theorem target_iff {n} (x y : Expr n true) (l : Line n) :
    target x y = some l ↔ x = lhs l ∧ y = rhs l := by
  cases x <;> cases l <;> simp [target, lhs, rhs]

/-- The two sides must each be fully consumed. A bracketed left side is
a store address: the outer brackets select the mode, not an extra load. -/
def readLine (ns : Names) (ts : Row) : Option (Line ns.length) :=
  match ts.splitOn (.sym 61) with
  | [xs, ys] => (readExpr ns xs).bind fun x => (readExpr ns ys).bind (target x)
  | _ => none

theorem readLine_iff (unique : ns.Nodup) (ts : Row) (l : Line ns.length) :
    readLine ns ts = some l ↔ ts = statement ns l := by
  constructor
  · intro ok
    unfold readLine at ok
    split at ok
    · rename_i xs ys eq
      obtain ⟨x, left, right⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨y, right, out⟩ := Option.bind_eq_some_iff.mp right
      obtain ⟨rfl, rfl⟩ := (target_iff _ _ _).mp out
      rw [← List.intercalate_splitOn (.sym 61) (xs := ts), eq,
        (readExpr_iff unique _ _).mp left, (readExpr_iff unique _ _).mp right,
        List.intercalate_cons_cons, List.intercalate_singleton, List.append_assoc]
      rfl
    · contradiction
  · rintro rfl
    unfold readLine statement
    rw [List.splitOn_append_cons_self_of_not_mem (no_equal _),
      List.splitOn_eq_singleton (no_equal _)]
    simp only [(readExpr_iff unique _ _).mpr rfl, Option.bind_some]
    exact (target_iff _ _ _).mpr ⟨rfl, rfl⟩

/-- Includes unknown destinations, references under arbitrarily many loads
and references on either side of a store. -/
theorem unknown (unique : ns.Nodup) {ts : Row} {x : Bytes}
    (used : Token.name x ∈ ts) (missing : x ∉ ns) : readLine ns ts = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro l ok
  rw [(readLine_iff unique _ _).mp ok] at used
  exact missing ((statement_tokens ns l _ used).resolve_left (by simp))

end FormLang.Stage2.NamedParse
