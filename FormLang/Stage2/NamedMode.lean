import FormLang.Stage2.NamedControl
import FormLang.Stage2.NamedVectorCompile

/-!
# Disjoint named source modes

At `program` in `bootstrap/registers.form`, the first two tokens of the
second nonempty row select the grammar. `vectors` is contextual: it can
also name a scalar register or a label. We reason about the byte grammar
and full spellings, not the execution of the guest lexer or its trie.
-/
namespace FormLang.Stage2.NamedMode
open NamedParse
open NamedControl (MarkedRow erase)

inductive Mode where
  | scalar
  | vector
  deriving DecidableEq

private def dispatch : Row → Mode
  | .name k :: tail =>
    if k = vectors then
      match tail with
      | .sym 61 :: _ | .sym 58 :: _ => .scalar
      | _ => .vector
    else .scalar
  | _ => .scalar

/-- Lexical dispatch, not a validity check. For instance, a bare `vectors`
selects the vector grammar, which then rejects the empty declaration. -/
def classify (xs : Bytes) : Option Mode :=
  (NamedControl.scan xs).map fun ts =>
    match NamedControl.rows ts with
    | _ :: second :: _ => dispatch (erase second)
    | _ => .scalar

private theorem command {ns : Names} {ts : MarkedRow} {c : NamedControl.Cmd ns.length}
    (form : NamedControl.Form ns ts c) : dispatch (erase ts) = .scalar := by
  cases c with
  | label x =>
    rw [NamedControl.Form] at form
    simp [form, erase, dispatch]
  | jump x =>
    rw [NamedControl.Form] at form
    rw [form]; rfl
  | branch a x =>
    obtain ⟨_, rfl, _⟩ := form
    rfl
  | scalar l =>
    rw [form.2]
    cases l with
    | assign d e => simp [statement_assign, dispatch]
    | store a e => rw [statement_store]; rfl

private theorem declaration (vs : Names) : dispatch (NamedVector.vectorHeader vs) = .vector := by
  cases vs <;> rfl

variable {xs : Bytes} {s : NamedControl.Program} {v : NamedVector.Program}

theorem scalar_mode (scalar : NamedControl.Parsed xs s) : classify xs = some .scalar := by
  obtain ⟨span, _, ts, hd, rs, tracks, rows, _, _, body⟩ := scalar
  rw [classify, NamedControl.scan_iff.mpr ⟨span, tracks⟩, Option.map_some, rows]
  cases rs with
  | nil => rfl
  | cons second rest =>
    generalize s.body = cs at body
    cases cs with
    | nil => exact False.elim body
    | cons c cs => exact congrArg some (command body.1)

theorem vector_mode (vector : NamedVector.Parsed xs v) : classify xs = some .vector := by
  obtain ⟨span, ts, tracks, hd, second, rest, rows, _, _, header, _⟩ := vector
  rw [classify, NamedControl.scan_iff.mpr ⟨span, tracks⟩, Option.map_some, rows]
  exact congrArg some ((congrArg dispatch header).trans (declaration _))

/-- No assumptions about either name table or the eventual code images. -/
theorem disjoint (scalar : NamedControl.Parsed xs s) (vector : NamedVector.Parsed xs v) : False := by
  have := (scalar_mode scalar).symm.trans (vector_mode vector)
  contradiction

theorem admitted_disjoint (scalar : NamedControl.Admitted xs s)
    (vector : NamedVector.Admitted xs v) : False :=
  disjoint scalar.1 vector.parsed

/-- On accepted bytes the lexical selector identifies exactly the admitting grammar. -/
theorem classify_iff (accepted : (∃ s, NamedControl.Admitted xs s) ∨ ∃ v, NamedVector.Admitted xs v) :
    (classify xs = some .scalar ↔ ∃ s, NamedControl.Admitted xs s) ∧
    (classify xs = some .vector ↔ ∃ v, NamedVector.Admitted xs v) := by
  rcases accepted with ⟨s, hs⟩ | ⟨v, hv⟩
  · rw [scalar_mode hs.1]
    exact ⟨iff_of_true rfl ⟨s, hs⟩, iff_of_false (by simp) fun ⟨_, hv⟩ => admitted_disjoint hs hv⟩
  · rw [vector_mode hv.parsed]
    exact ⟨iff_of_false (by simp) (fun ⟨_, hs⟩ => admitted_disjoint hs hv), iff_of_true rfl ⟨v, hv⟩⟩

namespace Cases

private def bytes (s : String) : Bytes := s.toList.map Char.toNat

theorem vectors_register :
    let xs := bytes "registers vectors\r\n# comment\r\nvectors = 1"
    classify xs = some .scalar ∧ NamedControl.translate xs = some (bytes "A 1\n0 0 1 0") ∧
      (NamedVector.parse xs).isNone = true := by decide +kernel

theorem vectors_label :
    let xs := bytes "registers x\nvectors:\ngoto vectors"
    classify xs = some .scalar ∧ NamedControl.translate xs = some (bytes "A 1\n7 0 0 0") ∧
      (NamedVector.parse xs).isNone = true := by decide +kernel

theorem vectors_header :
    let xs := bytes "registers vectors\nvectors a\na=a+a"
    classify xs = some .vector ∧ (NamedVector.translate xs).isSome = true ∧
      (NamedControl.parse xs).isNone = true := by decide +kernel

theorem empty_header :
    let xs := bytes "registers vectors\nvectors"
    classify xs = some .vector ∧ (NamedVector.parse xs).isNone = true ∧
      (NamedControl.parse xs).isNone = true := by decide +kernel

end Cases
end FormLang.Stage2.NamedMode
