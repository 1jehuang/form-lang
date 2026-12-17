import FormLang.Stage2.RegisterGuestPass
import FormLang.Stage2.RegisterGuestScanReject
import FormLang.Stage2.NamedControl
import FormLang.Stage2.NamedVectorCompile

/-!
# File bytes to statement entry on the running register assembler

The scanner initializes the dictionary and token tape from the framed
file. No initial keyword table, clean heap, register contents, or separate
validity of the declarations is assumed. Failure before the body covers
all visible frames, i.e. the supplied terminator is the first NUL. This
cut does not identify a malformed *body* as a declaration failure.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedParse (Bytes Names)
open NamedControl (MarkedRow rows)
open SelfHost

/-- Source-level declaration syntax, independent of a particular trace,
    storage layout, or the eventual validity of the body. -/
def DeclaredSource (xs : Bytes) (ns vs : Names) (rs : List MarkedRow) : Prop :=
  ∃ ts, NamedControl.scan xs = some ts ∧ Declares (rows ts) ns vs rs

variable {xs : Bytes} {s : St} {ns vs : Names} {rs : List MarkedRow}

theorem DeclaredSource.unique {ns' vs' rs'} (a : DeclaredSource xs ns vs rs)
    (b : DeclaredSource xs ns' vs' rs') : ns = ns' ∧ vs = vs' ∧ rs = rs' := by
  obtain ⟨_, scanA, left⟩ := a
  obtain ⟨_, scanB, right⟩ := b
  cases Option.some.inj (scanA.symm.trans scanB)
  exact left.unique right

theorem declaration_source (ok : DeclaredSource xs ns vs rs) (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d t, Run B.entry s B.next_line t ∧ ReadyBody d ns vs rs t := by
  obtain ⟨ts, scan, decl⟩ := ok
  obtain ⟨span, track⟩ := NamedControl.scan_iff.mp scan
  obtain ⟨d, u, run, ready⟩ := prepare span track input
  obtain ⟨t, pass, done⟩ := declaration ready decl
  exact ⟨d, t, run.trans pass, done⟩

theorem declaration_source_reject (nonzero : ∀ c ∈ xs, c ≠ 0)
    (bad : ¬∃ ns vs rs, DeclaredSource xs ns vs rs) (input : At s.mem 524288 (xs ++ [0])) :
    Pass.Rejected B.entry s := by
  cases scan : NamedControl.scan xs with
  | none => exact scan_reject nonzero scan input
  | some ts =>
    obtain ⟨span, track⟩ := NamedControl.scan_iff.mp scan
    obtain ⟨d, u, run, ready⟩ := prepare span track input
    have fail : ¬∃ ns vs rs, Declares (rows ts) ns vs rs := by
      rintro ⟨ns, vs, rs, decl⟩
      exact bad ⟨ns, vs, rs, ts, scan, decl⟩
    exact Pass.Rejected.prepend (declaration_reject ready track fail) run

/-- Total entry-to-declaration boundary on a first-NUL frame. -/
theorem declaration_result (nonzero : ∀ c ∈ xs, c ≠ 0) (input : At s.mem 524288 (xs ++ [0])) :
    (∃ ns vs rs d t, DeclaredSource xs ns vs rs ∧ Run B.entry s B.next_line t ∧ ReadyBody d ns vs rs t) ∨
    ((¬∃ ns vs rs, DeclaredSource xs ns vs rs) ∧ Pass.Rejected B.entry s) := by
  by_cases header : ∃ ns vs rs, DeclaredSource xs ns vs rs
  · obtain ⟨ns, vs, rs, ok⟩ := header
    obtain ⟨d, t, run, done⟩ := declaration_source ok input
    exact .inl ⟨ns, vs, rs, d, t, ok, run, done⟩
  · exact .inr ⟨header, declaration_source_reject nonzero header input⟩

/-- On parsed files the remaining marked rows are exactly those of the
    typed body, not a second tokenization of the input. -/
theorem prepare_scalar_parsed {p : NamedControl.Program} (ok : NamedControl.Parsed xs p)
    (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d rs t, Run B.entry s B.next_line t ∧ ReadyBody d p.names [] rs t ∧
      NamedControl.Body p.names rs p.body := by
  obtain ⟨span, decl, ts, hd, rs, track, split, g, spell, body⟩ := ok
  obtain ⟨d, u, run, ready⟩ := prepare span track input
  rw [split] at ready
  obtain ⟨t, pass, done⟩ := declaration_scalar ready decl g spell body
  exact ⟨d, rs, t, run.trans pass, done, body⟩

theorem prepare_vector_parsed {p : NamedVector.Program} (ok : NamedVector.Parsed xs p)
    (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d rs t, Run B.entry s B.next_line t ∧ ReadyBody d p.scalars p.groups rs t ∧
      NamedVector.Body p.scalars p.groups rs p.body := by
  obtain ⟨span, ts, track, hd, vd, rs, split, g, spell, groups, body⟩ := ok
  obtain ⟨d, u, run, ready⟩ := prepare span track input
  rw [split] at ready
  obtain ⟨t, pass, done⟩ := declaration_vector ready p.declared g spell groups
  exact ⟨d, rs, t, run.trans pass, done, body⟩

theorem prepare_scalar {p : NamedControl.Program} (ok : NamedControl.Admitted xs p)
    (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d rs t, Run B.entry s B.next_line t ∧ ReadyBody d p.names [] rs t ∧
      NamedControl.Body p.names rs p.body :=
  prepare_scalar_parsed ok.1 input

theorem prepare_vector {p : NamedVector.Program} (ok : NamedVector.Admitted xs p)
    (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d rs t, Run B.entry s B.next_line t ∧ ReadyBody d p.scalars p.groups rs t ∧
      NamedVector.Body p.scalars p.groups rs p.body :=
  prepare_vector_parsed ok.parsed input

end FormLang.Stage2.RegisterGuest
