import FormLang.Stage2.RegisterGuestPassInit
import FormLang.Stage2.NamedVectorParse

/-!
# Actual slot 8 declarations, from `declaration` to `next_line`

The two positive cuts accept exactly the header data provided by the
named parsers. `declaration_reject` covers *declaration* failures, not
later body or label failures. A raw token tape alone need not be lexical:
for rejection the required spelling and line facts follow from `Tracks`.

These are finite source executions (`Run`). No conclusion about safety
of a lowered machine image is assumed or asserted here.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedParse (Names Bytes header readHeader)
open NamedControl (Marked MarkedRow gap erase Tracks rows)

/-- Successful declaration dispatch on the marked rows. The scalar
    parser's nonempty check is deferred until the contextual test. -/
inductive Declares : List MarkedRow → Names → Names → List MarkedRow → Prop where
  | scalar {hd rs ns} (g : gap hd = false) (read : readHeader (erase hd) = some ns)
      (plain : ¬Pass.Selected rs) : Declares (hd :: rs) ns [] rs
  | vector {hd vd rs bank} (g : gap hd = false)
      (read : NamedVector.readDecls (erase hd) (erase vd) = some bank) :
      Declares (hd :: vd :: rs) bank.scalars bank.groups rs

variable {d : Dict} {s : St} {ns vs : Names} {hd vd ts : MarkedRow} {rs rest : List MarkedRow}

/-- Logical dispatch has a unique pair of banks and unique remaining
    rows, even when the body is not a program in either language. -/
theorem Declares.unique {ns' vs' rest'} (left : Declares rs ns vs rest)
    (right : Declares rs ns' vs' rest') : ns = ns' ∧ vs = vs' ∧ rest = rest' := by
  cases left with
  | scalar _ a plain =>
    cases right with
    | scalar _ b _ => exact ⟨Option.some.inj (a.symm.trans b), rfl, rfl⟩
    | vector _ b =>
      exact False.elim (plain (Pass.vector_header ((NamedVector.readDecls_iff _ _ _).mp b).2))
  | vector _ a =>
    cases right with
    | scalar _ _ plain =>
      exact False.elim (plain (Pass.vector_header ((NamedVector.readDecls_iff _ _ _).mp a).2))
    | vector _ b =>
      cases Option.some.inj (a.symm.trans b)
      exact ⟨rfl, rfl, rfl⟩

/-- The only name with two possible roles at the start of row two
    cannot steal a scalar command, including the legal label `vectors:`. -/
theorem Pass.scalar_body {cs : List (NamedControl.Cmd ns.length)}
    (body : NamedControl.Body ns rs cs) : ¬Selected rs := by
  cases rs with
  | nil => exact id
  | cons r rs =>
    cases cs with
    | nil => exact False.elim body
    | cons c cs =>
      have form := body.1
      rw [Selected]
      cases c with
      | label x =>
        rw [NamedControl.Form] at form
        simp [form, erase, VectorStart]
      | jump x =>
        rw [NamedControl.Form] at form
        simp [form, erase, VectorStart, NamedParse.gotoKey, NamedParse.vectors]
      | branch a x =>
        obtain ⟨_, rfl, _⟩ := form
        simp [erase, VectorStart, NamedParse.ifKey, NamedParse.vectors]
      | scalar l =>
        rw [form.2]
        cases l with
        | assign => simp [NamedParse.statement_assign, VectorStart]
        | store => simp [NamedParse.statement_store, VectorStart]

/-- Execution of an accepted header, without requiring any successful
    parse or valid label layout for the remaining statements. -/
theorem declaration (h : ReadyRows d rs s) (decl : Declares rs ns vs rest) :
    ∃ t, Run B.declaration s B.next_line t ∧ ReadyBody d ns vs rest t := by
  cases decl with
  | scalar g read plain =>
    obtain ⟨spell, ne, table⟩ := (NamedParse.readHeader_iff _ _).mp read
    obtain ⟨u, pre, loop⟩ := Pass.first_list h table g spell
    obtain ⟨t, run, done⟩ := Pass.scalar_only loop plain ne
    exact ⟨t, pre.trans run, done⟩
  | @vector hd vd rs bank g read =>
    obtain ⟨spell, groups⟩ := (NamedVector.readDecls_iff _ _ _).mp read
    obtain ⟨u, pre, loop⟩ := Pass.first_list h bank.declared.scalars g spell
    obtain ⟨t, run, done⟩ := Pass.second_list loop bank.declared.bank bank.declared.nonempty groups
    exact ⟨t, pre.trans run, done⟩

theorem declaration_scalar {cs : List (NamedControl.Cmd ns.length)} (h : ReadyRows d (hd :: rs) s)
    (decl : NamedParse.Declared ns) (g : gap hd = false) (spell : erase hd = header ns)
    (body : NamedControl.Body ns rs cs) :
    ∃ t, Run B.declaration s B.next_line t ∧ ReadyBody d ns [] rs t :=
  declaration h (.scalar g ((NamedParse.readHeader_iff _ _).mpr ⟨spell, decl⟩) (Pass.scalar_body body))

theorem declaration_vector (h : ReadyRows d (hd :: vd :: rs) s)
    (decl : NamedVector.Declared ns vs) (g : gap hd = false) (spell : erase hd = header ns)
    (groups : erase vd = NamedVector.vectorHeader vs) :
    ∃ t, Run B.declaration s B.next_line t ∧ ReadyBody d ns vs rs t :=
  declaration h (.vector (bank := ⟨ns, vs, decl⟩) g ((NamedVector.readDecls_iff _ _ _).mpr ⟨spell, groups⟩))

namespace Pass

private theorem split_clean {t : Marked} (head : t = lf ∨ Lexeme t.1)
    (tail : ∀ r ∈ ts.splitOn lf, Clean r) : ∀ r ∈ (t :: ts).splitOn lf, Clean r := by
  rw [List.splitOn_cons_eq_ite_modifyHead]
  split
  · exact List.forall_mem_cons.mpr ⟨by simp [Clean, erase], tail⟩
  · rename_i miss
    have lex := head.resolve_left (mt beq_iff_eq.mpr miss)
    generalize ts.splitOn lf = rs at tail ⊢
    cases rs with
    | nil => simp
    | cons r rs =>
      obtain ⟨ok, more⟩ := List.forall_mem_cons.mp tail
      exact List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨lex, ok⟩, more⟩

/-- Every name in a split row is an actual identifier and no line-feed
    token remains in any such row. -/
theorem clean_rows {dirty g : Bool} {xs : Bytes} (track : Tracks dirty g xs ts) :
    ∀ r ∈ rows ts, Clean r := by
  have all : ∀ r ∈ ts.splitOn lf, Clean r := by
    induction track with
    | done => simp [Clean, erase]
    | name id _ _ ih => exact split_clean (.inr id) ih
    | lit _ _ _ ih | sym _ _ ih => exact split_clean (.inr trivial) ih
    | line _ _ ih => exact split_clean (.inl rfl) ih
    | space _ _ ih | comment _ _ _ ih => exact ih
  intro r mem
  exact all r (List.mem_filter.mp mem).1

theorem reject (h : ReadyRows d rs s) (lex : ∀ r ∈ rs, Clean r)
    (bad : ¬∃ ns vs rest, Declares rs ns vs rest) : Rejected B.declaration s := by
  cases rs with
  | nil => exact no_rows h
  | cons hd rs =>
    obtain ⟨first, tail⟩ := List.forall_mem_cons.mp lex
    by_cases ok : ∃ ns, gap hd = false ∧ erase hd = header ns ∧ NamedParse.Table ns
    · obtain ⟨ns, g, spell, table⟩ := ok
      obtain ⟨u, pre, loop⟩ := first_list h table g spell
      refine Rejected.prepend ?_ pre
      by_cases useVectors : Selected rs
      · cases rs with
        | nil => exact False.elim useVectors
        | cons vd rs =>
          refine bad_vector loop useVectors (List.forall_mem_cons.mp tail).1 ?_
          rintro ⟨vs, groups, bank, ne⟩
          let decl : NamedVector.Header := ⟨ns, vs, table, ne, bank⟩
          exact bad ⟨_, _, _, .vector (bank := decl) g
            ((NamedVector.readDecls_iff _ _ _).mpr ⟨spell, groups⟩)⟩
      · by_cases empty : ns = []
        · subst ns; exact empty_scalar loop useVectors
        · exact False.elim (bad ⟨ns, [], rs, .scalar g
            ((NamedParse.readHeader_iff _ _).mpr ⟨spell, empty, table⟩) useVectors⟩)
    · exact bad_first h first ok

end Pass

/-- Empty, missing, malformed, reserved, duplicate, overlapping,
    over-capacity and empty-bank declarations all halt unpublished. -/
theorem declaration_reject {xs : Bytes} (h : ReadyRows d (rows ts) s) (track : Tracks false false xs ts)
    (bad : ¬∃ ns vs rest, Declares (rows ts) ns vs rest) :
    ∃ t, Run B.declaration s B.halt t ∧ t.mem 524285 = 0 ∧ t.mem 524287 = 0 :=
  Pass.reject h (Pass.clean_rows track) bad

end FormLang.Stage2.RegisterGuest
