import FormLang.Stage2.NamedVectorAction
import FormLang.Stage2.NamedControlParse

/-!
# Byte grammar of mixed named vector programs

The input is the ASCII file before the NUL, after any earlier preprocessing.
`Tracks` specifies maximal runs, decimal checks, comments and gap bits on
those bytes. Each nonempty row after the two declarations is exactly one
ordinary command or vector action. Scratch, stack, literal span, output and
label checks belong to the subsequent pass.
-/
namespace FormLang.Stage2.NamedVector
open NamedParse
open NamedControl (Cmd MarkedRow erase gap Tracks readCmd readCmd_table_iff)

inductive Stmt (n m : Nat) where
  | control (c : Cmd n)
  | vector (a : Action n m)

variable {ns vs : Names} {ts : MarkedRow}

/-- A vector action always mentions a vector name even if its only input
is a scalar literal. No scalar assignment, including a store, can do so. -/
theorem Spells.witness {a : Action ns.length vs.length} (h : Spells ns vs ts a) :
    ∃ i : Fin vs.length, Token.name (vs.get i) ∈ erase ts := by
  rw [h.1]
  cases a with
  | assign d _ => exact ⟨d, .head _⟩
  | store _ d => exact ⟨d, List.mem_append_right _ (.tail _ (.head _))⟩

private theorem vector_only (ok : Declared ns vs) {a : Action ns.length vs.length}
    (h : Spells ns vs ts a) : readCmd ns ts = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro c read
  have form := (readCmd_table_iff ok.scalars c).mp read
  have spell := h.1
  cases c with
  | scalar l =>
    obtain ⟨i, mem⟩ := h.witness
    rw [form.2] at mem
    exact ok.separate i ((statement_tokens ns l _ mem).resolve_left (by simp))
  | label x | jump x =>
    unfold NamedControl.Form at form
    subst ts
    cases a <;> simp [erase, tokens, address, expression] at spell
  | branch t x =>
    obtain ⟨body, rfl, _⟩ := form
    cases a with
    | assign d rhs =>
      have name := (ok.bank.2.2 _ (List.get_mem vs d)).1
      rw [tokens] at spell
      exact name.2.2.1 (Token.name.inj (List.cons.inj spell).1).symm
    | store => simp [erase, tokens, address, expression] at spell

def Form (ns vs : Names) (ts : MarkedRow) : Stmt ns.length vs.length → Prop
  | .control c => NamedControl.Form ns ts c
  | .vector a => Spells ns vs ts a

def readStmt (ns vs : Names) (ts : MarkedRow) : Option (Stmt ns.length vs.length) :=
  match readCmd ns ts with
  | some c => some (.control c)
  | none => (readAction ns vs ts).map Stmt.vector

theorem readStmt_iff (ok : Declared ns vs) (s : Stmt ns.length vs.length) :
    readStmt ns vs ts = some s ↔ Form ns vs ts s := by
  constructor
  · intro h
    unfold readStmt at h
    split at h
    · rename_i read; cases h; exact (readCmd_table_iff ok.scalars _).mp read
    · obtain ⟨a, hit, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (readAction_iff ok _ _).mp hit
  · cases s with
    | control c => intro h; rw [readStmt, (readCmd_table_iff ok.scalars c).mpr h]
    | vector a => intro h; rw [readStmt, vector_only ok h, (readAction_iff ok ts a).mpr h]; rfl

def Body (ns vs : Names) : List MarkedRow → List (Stmt ns.length vs.length) → Prop
  | [], [] => True
  | ts :: rs, s :: ss => Form ns vs ts s ∧ Body ns vs rs ss
  | _, _ => False

theorem readBody_iff (ok : Declared ns vs) (rs : List MarkedRow) (ss : List (Stmt ns.length vs.length)) :
    rs.mapM (readStmt ns vs) = some ss ↔ Body ns vs rs ss := by
  induction rs generalizing ss with
  | nil => cases ss <;> simp [Body]
  | cons r rs ih =>
    rw [List.mapM_cons]
    cases ss <;> simp [bind, pure, Option.bind_eq_some_iff, readStmt_iff ok, ih, Body]

/-- Counts and positional references in a parsed program are intrinsically
bounded. The only way the byte parser constructs this evidence is by the
incremental declaration checks in `NamedVectorNames`. -/
structure Header where
  scalars : Names
  groups : Names
  declared : Declared scalars groups

structure Program extends Header where
  body : List (Stmt scalars.length groups.length)

def readDecls (first second : Row) : Option Header :=
  match hs : readRegisters first with
  | none => none
  | some ns => match hv : readVectors ns second with
    | none => none
    | some vs =>
      have names := (readRegisters_iff _ _).mp hs
      have v := (readVectors_iff _ _ _).mp hv
      some ⟨ns, vs, names.2, v.2.2, v.2.1⟩

theorem readDecls_iff (first second : Row) (d : Header) :
    readDecls first second = some d ↔ first = header d.scalars ∧ second = vectorHeader d.groups := by
  constructor
  · intro h
    unfold readDecls at h
    split at h <;> try contradiction
    rename_i hs
    split at h <;> try contradiction
    rename_i hv
    cases h
    exact ⟨((readRegisters_iff _ _).mp hs).1, ((readVectors_iff _ _ _).mp hv).1⟩
  · rintro ⟨rfl, rfl⟩
    unfold readDecls
    have hs := (readRegisters_iff _ _).mpr ⟨rfl, d.declared.scalars⟩
    have hv := (readVectors_iff _ _ _).mpr ⟨rfl, d.declared.bank, d.declared.nonempty⟩
    split <;> rename_i h <;> rw [hs] at h <;> cases h
    split <;> rename_i h <;> rw [hv] at h <;> cases h
    rfl

theorem bad_declaration (bad : ¬ Declared ns vs) :
    readDecls (header ns) (vectorHeader vs) = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  rintro ⟨ss, gs, decl⟩ ok
  obtain ⟨left, right⟩ := (readDecls_iff _ _ _).mp ok
  have l : ns = ss := (List.map_inj_right (fun _ _ => Token.name.inj)).mp (List.cons.inj left).2
  have r : vs = gs := (List.map_inj_right (fun _ _ => Token.name.inj)).mp (List.cons.inj right).2
  exact bad (l.symm ▸ r.symm ▸ decl)

def readRows : List MarkedRow → Option Program
  | hd :: vd :: rs => if gap hd then none else
      (readDecls (erase hd) (erase vd)).bind fun d =>
        (rs.mapM (readStmt d.scalars d.groups)).map (Program.mk d)
  | _ => none

def parse (xs : Bytes) : Option Program :=
  (NamedControl.scan xs).bind fun stream => readRows (NamedControl.rows stream)

def Syntax (rs : List MarkedRow) (p : Program) : Prop :=
  ∃ hd vd rest, rs = hd :: vd :: rest ∧ gap hd = false ∧ erase hd = header p.scalars ∧
    erase vd = vectorHeader p.groups ∧ Body p.scalars p.groups rest p.body

theorem readRows_iff (rs : List MarkedRow) (p : Program) : readRows rs = some p ↔ Syntax rs p := by
  match rs with
  | [] | [_] => simp [readRows, Syntax]
  | hd :: vd :: rest =>
    constructor
    · intro h
      rw [readRows] at h
      split at h
      · contradiction
      · rename_i start
        obtain ⟨d, heads, more⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ss, read, rfl⟩ := Option.map_eq_some_iff.mp more
        obtain ⟨l, r⟩ := (readDecls_iff _ _ d).mp heads
        exact ⟨_, _, _, rfl, Bool.eq_false_iff.mpr start, l, r, (readBody_iff d.declared _ _).mp read⟩
    · rintro ⟨_, _, _, eq, g, l, r, body⟩
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      rw [readRows, g, (readDecls_iff _ _ p.toHeader).mpr ⟨l, r⟩]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, (readBody_iff p.declared _ _).mpr body]
      rfl

def Parsed (xs : Bytes) (p : Program) : Prop :=
  Span xs ∧ ∃ ts, Tracks false false xs ts ∧ Syntax (NamedControl.rows ts) p

variable {xs : Bytes} {p q : Program}

/-- Bidirectional byte grammar, including comments, CR/LF and an optional
final line break. No scan, lookup or scalar parsing hypothesis is needed. -/
theorem parse_iff : parse xs = some p ↔ Parsed xs p := by
  simp only [parse, Parsed, Option.bind_eq_some_iff, NamedControl.scan_iff, readRows_iff]
  constructor
  · rintro ⟨stream, ⟨span, track⟩, body⟩; exact ⟨span, _, track, body⟩
  · rintro ⟨span, stream, track, body⟩; exact ⟨_, ⟨span, track⟩, body⟩

theorem parse_reject : parse xs = none ↔ ¬∃ p, Parsed xs p := by
  simp [Option.eq_none_iff_forall_ne_some, parse_iff]

theorem Parsed.unique (h : Parsed xs p) (k : Parsed xs q) : p = q :=
  Option.some.inj ((parse_iff.mpr h).symm.trans (parse_iff.mpr k))

end FormLang.Stage2.NamedVector
