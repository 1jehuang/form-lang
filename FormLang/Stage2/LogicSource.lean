import FormLang.Stage2.LogicSourceStatement
import FormLang.Stage2.LogicSourceTactics

/-!
The single logical job of `bootstrap/logic_source.form`. Inputs are the two
byte slices on either side of LF, without the final NUL. No `use` expansion,
DAG construction, instance-table allocation or execution of guest code is
assumed here. `LogicLedger.admissible` is the guard for the nil and cons passes.
-/
namespace FormLang.Stage2.LogicSource
open LogicLedger

private def allowed (s : Statement) : Option Nat → Bool
  | none => true
  | some x => admissible x s

/-- A clause and proof before any module-level prefixes. The payload is only
canonical tactic triples: no count, root, nodes or table words. -/
def parse (goal tactics : List Nat) : Option (Statement × Option Nat × List Nat) := do
  guard (goal.length + 1 + tactics.length ≤ 262144)
  let gs ← lex goal
  let ts ← lex tactics
  let (inductOn, steps) ← LogicSource.tactics ts
  let s ← statement gs
  guard (allowed s inductOn)
  return (s, inductOn, pack steps)

/-- The byte-level grammar with the algorithm's syntactic resource limits.
The separate frame allocation limit depends on the interning pass. -/
structure Parsed (goal script : Bytes) (s : Statement) (inductOn : Option Nat)
    (steps : List LogicCheck.Tactic) : Prop where
  size : goal.length + 1 + script.length ≤ 262144
  claim : ∃ ts, Lex goal ts ∧ Formula 129 .outer .loose ts s []
  proof : ∃ ts, Lex script ts ∧ Proof ts inductOn steps
  count : steps.length ≤ 8192
  induction : ∀ x, inductOn = some x → admissible x s = true

private theorem allowed_iff {s ind} :
    allowed s ind = true ↔ ∀ x, ind = some x → admissible x s = true := by
  cases ind <;> simp [allowed]

private theorem guard_iff {p : Prop} [Decidable p] : (guard p : Option Unit) = some () ↔ p := by
  by_cases h : p <;> simp [guard, h]

variable {goal script : Bytes} {s : Statement} {ind : Option Nat} {raw : List Nat}

/-- The executable parser accepts exactly the bounded grammar, including
the spelling-based induction guard. It consumes both slices in full. -/
theorem parse_iff : parse goal script = some (s, ind, raw) ↔
    ∃ steps, Parsed goal script s ind steps ∧ raw = pack steps := by
  constructor
  · intro ok
    unfold parse at ok
    obtain ⟨⟨⟩, size, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨gs, goalLex, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ts, tacticLex, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨index, steps⟩, proof, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨claim, formula, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨⟩, legal, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨h, count⟩ := tactics_iff.mp proof
    exact ⟨steps, ⟨guard_iff.mp size, ⟨gs, lex_iff.mp goalLex, statement_iff.mp formula⟩,
      ⟨ts, lex_iff.mp tacticLex, h⟩, count, allowed_iff.mp (guard_iff.mp legal)⟩, rfl⟩
  · rintro ⟨steps, ⟨size, ⟨gs, glex, claim⟩, ⟨ts, tlex, proof⟩, count, legal⟩, rfl⟩
    simp only [parse, guard_iff.mpr size, lex_iff.mpr glex, lex_iff.mpr tlex,
      tactics_iff.mpr ⟨proof, count⟩, statement_iff.mpr claim, guard_iff.mpr (allowed_iff.mpr legal),
      Bind.bind, Option.bind]
    rfl

theorem parse_count (ok : parse goal script = some (s, ind, raw)) :
    raw.length % 3 = 0 ∧ 0 < raw.length / 3 ∧ raw.length / 3 ≤ 8192 := by
  obtain ⟨steps, parsed, rfl⟩ := parse_iff.mp ok
  obtain ⟨_, _, h⟩ := parsed.proof
  have := h.nonempty
  have := parsed.count
  rw [pack_length]
  omega

theorem parse_induction {x} (ok : parse goal script = some (s, some x, raw)) :
    admissible x s = true := by
  obtain ⟨_, h, _⟩ := parse_iff.mp ok
  exact h.induction x rfl

/-- The exact commands decoded from *any* frame with this header and raw
payload, with no conditions on the root, nodes or instance tables. -/
theorem parse_script (ok : parse goal script = some (s, ind, raw)) :
    ∃ steps, Parsed goal script s ind steps ∧ Numbered 0 steps ∧
      steps.length = raw.length / 3 ∧ ∀ root tail,
        LogicCheck.script (raw.length / 3 :: root :: (raw ++ tail)) = some steps := by
  obtain ⟨steps, parsed, rfl⟩ := parse_iff.mp ok
  obtain ⟨_, _, h⟩ := parsed.proof
  refine ⟨steps, parsed, h.numbered, ?_, ?_⟩
  · rw [pack_length]; omega
  · rw [show (pack steps).length / 3 = steps.length by rw [pack_length]; omega]
    exact pack_script parsed.count

end FormLang.Stage2.LogicSource
