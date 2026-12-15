import FormLang.Stage2.NamedParseExpr

/-!
# Whole-file named scalar syntax and resolution

The fragment is exactly one `registers` declaration followed by one or
more scalar assignments or stores. There is no prefix-success case. A
label, jump, vector declaration or proof is outside the fragment, not a
claim about rejection of such programs by the full toolchain.
-/
namespace FormLang.Stage2.NamedParse
open NamedScalar

structure Program where
  names : Names
  body : List (Line names.length)

def Program.forms (p : Program) : List Row :=
  header p.names :: p.body.map (statement p.names)

def Program.Valid (p : Program) : Prop := Declared p.names ∧ p.body ≠ []

/-- A byte-level spelling condition. `Scans` uses ASCII classes, maximal
runs, decimal values and explicit comment boundaries, not `scan`. -/
def Spells (xs : Bytes) (rs : List Row) : Prop := ∃ ts, Scans xs ts ∧ rows ts = rs

def Parsed (xs : Bytes) (p : Program) : Prop := Span xs ∧ p.Valid ∧ Spells xs p.forms

def readRows : List Row → Option Program
  | [] => none
  | decl :: body => (readHeader decl).bind fun ns =>
      ((body.mapM (readLine ns)).filter (!·.isEmpty)).map (Program.mk ns)

def parse (xs : Bytes) : Option Program := (scan xs).bind fun ts => readRows (rows ts)

theorem readRows_iff (rs : List Row) (p : Program) :
    readRows rs = some p ↔ p.Valid ∧ rs = p.forms := by
  cases rs with
  | nil => simp [readRows, Program.forms]
  | cons decl body =>
    constructor
    · intro ok
      rw [readRows] at ok
      obtain ⟨ns, head, tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ls, lines, rfl⟩ := Option.map_eq_some_iff.mp tail
      obtain ⟨rfl, valid⟩ := (readHeader_iff _ _).mp head
      obtain ⟨lines, ne⟩ := Option.filter_eq_some_iff.mp lines
      obtain rfl := (readList_iff (readLine_iff valid.2.1) _ _).mp lines
      exact ⟨⟨valid, by simpa using ne⟩, rfl⟩
    · rintro ⟨⟨valid, ne⟩, eq⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rw [readRows, (readHeader_iff _ _).mpr ⟨rfl, valid⟩, Option.bind_some]
      apply Option.map_eq_some_iff.mpr
      refine ⟨p.body, Option.filter_eq_some_iff.mpr ⟨?_, by simpa using ne⟩, rfl⟩
      exact (readList_iff (readLine_iff valid.2.1) _ _).mpr rfl

/-- Bidirectional byte-level grammar. No prior successful scan, parse or
name lookup is assumed. Resource admission is a separate lowering check. -/
theorem parse_iff (xs : Bytes) (p : Program) : parse xs = some p ↔ Parsed xs p := by
  unfold parse Parsed Spells
  simp only [Option.bind_eq_some_iff, scan_iff, readRows_iff]
  constructor
  · rintro ⟨ts, ⟨span, scan⟩, valid, eq⟩
    exact ⟨span, valid, ts, scan, eq⟩
  · rintro ⟨span, valid, ts, scan, eq⟩
    exact ⟨ts, ⟨span, scan⟩, valid, eq⟩

theorem parse_reject (xs : Bytes) : parse xs = none ↔ ¬ ∃ p, Parsed xs p := by
  simp [Option.eq_none_iff_forall_ne_some, parse_iff]

variable {xs : Bytes} {p q : Program} {ns : Names} {body : List Row}

theorem Parsed.unique (h : Parsed xs p) (k : Parsed xs q) : p = q :=
  Option.some.inj (((parse_iff _ _).mpr h).symm.trans ((parse_iff _ _).mpr k))

theorem Spells.unique {rs ss : List Row} (h : Spells xs rs) (k : Spells xs ss) : rs = ss := by
  obtain ⟨ts, ht, rfl⟩ := h
  obtain ⟨us, hu, rfl⟩ := k
  exact congrArg rows (ht.unique hu)

/-- Invert the source declaration before making any well-formedness or
resolution assumption about its names. -/
private theorem declaration (input : Spells xs (header ns :: body)) (ok : Parsed xs p) :
    ns = p.names ∧ body = p.body.map (statement p.names) := by
  obtain ⟨h, b⟩ := List.cons.inj (input.unique ok.2.2)
  exact ⟨(List.map_inj_right (fun _ _ => Token.name.inj)).mp (List.cons.inj h).2, b⟩

theorem bad_declaration (input : Spells xs (header ns :: body)) (bad : ¬Declared ns) :
    parse xs = none := by
  apply (parse_reject _).mpr
  rintro ⟨p, ok⟩
  exact bad ((declaration input ok).1.symm ▸ ok.2.1.1)

theorem bad_statement {ts : Row} (input : Spells xs (header ns :: body)) (inside : ts ∈ body)
    (bad : ∀ l, ts ≠ statement ns l) : parse xs = none := by
  apply (parse_reject _).mpr
  rintro ⟨p, ok⟩
  obtain ⟨rfl, rfl⟩ := declaration input ok
  obtain ⟨l, _, eq⟩ := List.mem_map.mp inside
  exact bad l eq.symm

theorem bad_reference {ts : Row} {x : Bytes} (input : Spells xs (header ns :: body))
    (inside : ts ∈ body) (use : Token.name x ∈ ts) (missing : x ∉ ns) : parse xs = none := by
  apply bad_statement input inside
  rintro l rfl
  exact missing ((statement_tokens ns l _ use).resolve_left (by simp))

end FormLang.Stage2.NamedParse
