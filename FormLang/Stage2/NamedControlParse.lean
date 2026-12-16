import FormLang.Stage2.NamedControlTest

/-!
# Named scalar files with control flow

Only register declarations exclude the three reserved names. A colon
immediately following any name binds a label, even `goto:`, `if:` or
`vectors:`. Labels and register references are resolved independently.
This is the scalar-only grammar, not rejection of the vector language.
`parse` checks syntax and declarations. Duplicate or missing labels,
resource guards and a label-only body are checked by the two passes.
-/
namespace FormLang.Stage2.NamedControl
open NamedParse NamedScalar

variable {ns : Names} {ts : MarkedRow} {x : Bytes}

def Form (ns : Names) (ts : MarkedRow) : Cmd ns.length → Prop
  | .label x => ts = [(.name x, false), (.sym 58, false)]
  | .jump x => ts = [(.name gotoKey, false), (.name x, true)]
  | .branch a x => IfForm ns ts a x
  | .scalar l => gap ts = false ∧ erase ts = statement ns l

private def short (n : Nat) : MarkedRow → Option (Cmd n)
  | [(.name x, false), (.sym 58, false)] => some (.label x)
  | [(.name k, false), (.name x, true)] => if k = gotoKey then some (.jump x) else none
  | _ => none

private theorem short_cases {n} {c : Cmd n} (ok : short n ts = some c) :
    (∃ x, ts = [(.name x, false), (.sym 58, false)] ∧ c = .label x) ∨
    (∃ x, ts = [(.name gotoKey, false), (.name x, true)] ∧ c = .jump x) := by
  unfold short at ok
  split at ok
  · cases ok; exact .inl ⟨_, rfl, rfl⟩
  · split at ok
    · rename_i h; subst h; cases ok; exact .inr ⟨_, rfl, rfl⟩
    · contradiction
  · contradiction

private theorem long {a : Test ns.length} (h : IfForm ns ts a x) : short ns.length ts = none := by
  have more : 2 < ts.length := by
    obtain ⟨body, rfl, _⟩ := h
    simp
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro c ok
  rcases short_cases ok with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp at more

/-- The three dispatches cannot steal a scalar statement. In particular,
`vectors` may be a scalar register, but `if` and `goto` may not. -/
private theorem scalar_only (decl : Table ns) {l : Line ns.length}
    (spell : erase ts = statement ns l) : short ns.length ts = none ∧ readIf ns ts = none := by
  have noColon : Token.sym 58 ∉ erase ts := by
    rw [spell]
    intro h
    have := statement_tokens ns l _ h
    simp [ExprToken] at this
  have name (k : Bytes) (mem : Token.name k ∈ erase ts) : Register k := by
    rw [spell] at mem
    exact decl.2.2 k ((statement_tokens ns l _ mem).resolve_left (by simp))
  constructor
  · apply Option.eq_none_iff_forall_ne_some.mpr
    intro c ok
    rcases short_cases ok with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact noColon (by simp [erase])
    · exact (name gotoKey (by simp [erase])).2.2.2 rfl
  · apply Option.eq_none_iff_forall_ne_some.mpr
    rintro ⟨a, x⟩ ok
    obtain ⟨body, rfl, _⟩ := (readIf_iff decl.1 a x).mp ok
    exact (name ifKey (by simp [erase])).2.2.1 rfl

def readCmd (ns : Names) (ts : MarkedRow) : Option (Cmd ns.length) :=
  match short ns.length ts with
  | some c => some c
  | none => match readIf ns ts with
    | some (a, x) => some (.branch a x)
    | none => if gap ts then none else (readLine ns (erase ts)).map Cmd.scalar

/-- The line parser itself needs no positive scalar-count hypothesis.
That separate check belongs to the scalar-only header. -/
theorem readCmd_table_iff (decl : Table ns) (c : Cmd ns.length) :
    readCmd ns ts = some c ↔ Form ns ts c := by
  constructor
  · intro ok
    unfold readCmd at ok
    split at ok
    · rename_i h; cases ok
      rcases short_cases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
    · split at ok
      · rename_i h; cases ok; exact (readIf_iff decl.1 _ _).mp h
      · split at ok
        · contradiction
        · rename_i h
          obtain ⟨l, read, rfl⟩ := Option.map_eq_some_iff.mp ok
          exact ⟨Bool.eq_false_iff.mpr h, (readLine_iff decl.1 _ _).mp read⟩
  · cases c with
    | label x => rintro rfl; rfl
    | jump x => rintro rfl; rfl
    | branch a x =>
      intro form
      rw [readCmd, long form, (readIf_iff decl.1 a x).mpr form]
    | scalar l =>
      rintro ⟨g, spell⟩
      obtain ⟨pair, control⟩ := scalar_only decl spell
      rw [readCmd, pair, control, g, (readLine_iff decl.1 _ _).mpr spell]; rfl

theorem readCmd_iff (decl : Declared ns) (c : Cmd ns.length) :
    readCmd ns ts = some c ↔ Form ns ts c := readCmd_table_iff decl.2 c

/-- Every nonempty line must be accounted for, and no line can expand
to more than one command. -/
def Body (ns : Names) : List MarkedRow → List (Cmd ns.length) → Prop
  | [], [] => True
  | ts :: rs, c :: cs => Form ns ts c ∧ Body ns rs cs
  | _, _ => False

theorem readBody_iff (decl : Declared ns) (rs : List MarkedRow) (cs : List (Cmd ns.length)) :
    rs.mapM (readCmd ns) = some cs ↔ Body ns rs cs := by
  induction rs generalizing cs with
  | nil => cases cs <;> simp [Body]
  | cons r rs ih =>
    rw [List.mapM_cons]
    cases cs <;> simp [bind, pure, Option.bind_eq_some_iff, readCmd_iff decl, ih, Body]

structure Program where
  names : Names
  body : List (Cmd names.length)

def readRows : List MarkedRow → Option Program
  | [] => none
  | hd :: rs => if gap hd then none else
      (readHeader (erase hd)).bind fun ns => (rs.mapM (readCmd ns)).map (Program.mk ns)

def parse (xs : Bytes) : Option Program := (scan xs).bind fun ts => readRows (rows ts)

def Parsed (xs : Bytes) (p : Program) : Prop :=
  Span xs ∧ Declared p.names ∧ ∃ ts hd rs, Tracks false false xs ts ∧ rows ts = hd :: rs ∧
    gap hd = false ∧ erase hd = header p.names ∧ Body p.names rs p.body

private theorem readRows_iff (lines : List MarkedRow) (p : Program) :
    readRows lines = some p ↔ Declared p.names ∧ ∃ hd rs, lines = hd :: rs ∧
      gap hd = false ∧ erase hd = header p.names ∧ Body p.names rs p.body := by
  cases lines with
  | nil => simp [readRows]
  | cons hd rs =>
    constructor
    · intro ok
      rw [readRows] at ok
      split at ok
      · contradiction
      · rename_i h
        obtain ⟨ns, names, tail⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨cs, read, rfl⟩ := Option.map_eq_some_iff.mp tail
        obtain ⟨spell, decl⟩ := (readHeader_iff _ _).mp names
        exact ⟨decl, hd, rs, rfl, Bool.eq_false_iff.mpr h, spell, (readBody_iff decl _ _).mp read⟩
    · rintro ⟨decl, h, rest, eq, g, spell, body⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rw [readRows, g, (readHeader_iff _ _).mpr ⟨spell, decl⟩]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, (readBody_iff decl _ _).mpr body]
      rfl

variable {xs : Bytes} {p q : Program}

theorem parse_iff : parse xs = some p ↔ Parsed xs p := by
  unfold parse Parsed
  simp only [Option.bind_eq_some_iff, scan_iff, readRows_iff]
  constructor
  · rintro ⟨ts, ⟨span, track⟩, decl, hd, rs, h⟩
    exact ⟨span, decl, ts, hd, rs, track, h⟩
  · rintro ⟨span, decl, ts, hd, rs, track, h⟩
    exact ⟨ts, ⟨span, track⟩, decl, hd, rs, h⟩

theorem parse_reject : parse xs = none ↔ ¬ ∃ p, Parsed xs p := by
  simp [Option.eq_none_iff_forall_ne_some, parse_iff]

theorem Parsed.unique (h : Parsed xs p) (k : Parsed xs q) : p = q :=
  Option.some.inj ((parse_iff.mpr h).symm.trans (parse_iff.mpr k))

end FormLang.Stage2.NamedControl
