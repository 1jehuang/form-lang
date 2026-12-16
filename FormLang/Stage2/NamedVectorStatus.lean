import FormLang.Stage2.NamedVectorCompile

/-!
# Distinguish early and late assembler errors

At `header` the assembler sets `[524285]` before it resolves jumps and
prints the Sys text. On a late failure this cell remains positive. Only
`publish` changes `[524287]` from zero. This models the two statuses, not
the unpublished contents of the output buffer or untouched `[524286]`.
-/
namespace FormLang.Stage2.NamedVector
open NamedParse (Bytes)

variable {xs : Bytes} {p : Program}

def reached (xs : Bytes) : Option Program := (parse xs).filter fun p => (prepare p).isSome

def status (xs : Bytes) : Nat × Nat :=
  ((reached xs).elim 0 fun p => p.records.length,
   (translate xs).elim 0 fun (plan, text) => plan.length + text.length)

theorem reached_iff : reached xs = some p ↔ Parsed xs p ∧ Ready p ∧ p.count < 16384 := by
  rw [reached, Option.filter_eq_some_iff, parse_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨parsed, t, h⟩
    obtain ⟨ready, bound, _⟩ := prepare_iff.mp h
    exact ⟨parsed, ready, bound⟩
  · rintro ⟨parsed, ready, bound⟩; exact ⟨parsed, _, prepare_iff.mpr ⟨ready, bound, rfl⟩⟩

theorem Admitted.reached (h : Admitted xs p) : NamedVector.reached xs = some p :=
  reached_iff.mpr ⟨h.parsed, h.checked.toReady, (lower_iff.mp h.lowered).2.1⟩

theorem Admitted.status (h : Admitted xs p) :
    NamedVector.status xs = (p.records.length, (p.records ++ p.text).length) := by
  simp [NamedVector.status, h.reached, h.published]

theorem prefix_zero : (status xs).1 = 0 ↔ ¬ ∃ p, Parsed xs p ∧ Ready p ∧ p.count < 16384 := by
  simp only [status, ← reached_iff, ← Option.isSome_iff_exists]
  cases reached xs <;> simp [Program.records]

theorem total_zero : (status xs).2 = 0 ↔ ¬ ∃ p, Admitted xs p := by
  rw [← translate_reject, status]
  cases eq : translate xs with
  | none => simp
  | some pair =>
    obtain ⟨plan, text⟩ := pair
    have := (publication_bounds eq).1
    change plan.length + text.length = 0 ↔ some (plan, text) = none
    exact iff_of_false (by omega) (by simp)

/-- A lexical/declaration/operand error, failed local guard, duplicate
label or empty body prevents either status cell from being set. -/
theorem early_failure : status xs = (0, 0) ↔ ¬ ∃ p, Parsed xs p ∧ Ready p ∧ p.count < 16384 := by
  constructor
  · intro h; exact prefix_zero.mp (by rw [h])
  · intro no
    refine Prod.ext (prefix_zero.mpr no) (total_zero.mpr ?_)
    rintro ⟨p, h⟩; exact no ⟨_, reached_iff.mp h.reached⟩

/-- Undefined jumps (even unreachable ones) and oversized decimal output
are the only failures that leave a nonzero plan count. -/
theorem late_failure (parsed : Parsed xs p) (ready : Ready p) (room : p.count < 16384) :
    (status xs).1 = p.records.length ∧ 0 < (status xs).1 ∧
    ((status xs).2 = 0 ↔ (∃ x ∈ references p.body, x ∉ labels p.body) ∨ Resource.maxText < p.text.length) := by
  have hit := reached_iff.mpr ⟨parsed, ready, room⟩
  have plan : (status xs).1 = p.records.length := by rw [status, hit]; rfl
  refine ⟨plan, by rw [plan]; simp [Program.records], ?_⟩
  rw [total_zero, ← translate_reject, parsed.reject]
  have bound : Checked p ↔ ∀ x ∈ references p.body, x ∈ labels p.body :=
    ⟨Checked.bound, fun h => ⟨ready, h⟩⟩
  simp [bound]

end FormLang.Stage2.NamedVector
