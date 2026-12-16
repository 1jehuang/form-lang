import FormLang.Stage2.LogicFormulaGuestPasses
import FormLang.Stage2.LogicRadixGuest

/-!
# Slot 12: from the script handoff to `parsed`

This combines the actual `begin`, stack, ledger, radix and return paths.
The only input syntax to `Prepared.formula_raw` is the already executed
script. The goal tape may include deferred lexer errors. No hypothesis
about interning, a goal parse, initialized scratch RAM, or eventual
logical validity is needed. `Output` is pre-erasure, before the instance
pass and the publication check, not a certificate for a published frame.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Tokens Formula ident pack pack_length)
open LogicLedger (Statement admissible)
open LogicCheck (Tactic)
open SelfHost SelfHost.Stage1
open Tactics

/-- Exact script, root and universal ownership at the `parsed` cursor. -/
structure Climb.Output (addr : Bytes → Nat) (s : St) (f : Radix.Table) (x : Statement)
    (ind : Option Nat) (steps : List Tactic) : Prop extends Climb.Result addr s f x ind where
  count : s.mem 1048576 = steps.length
  triples : At s.mem 1048578 (pack steps)
  first : s.mem 5002 = 524290 + 3 * steps.length
  indices : s.regs R.indices = width steps
  bound : steps.length ≤ 8192
  width_bound : s.regs R.indices ≤ steps.length
  selected : ∀ {w}, addr w ≠ 0 → (s.regs R.variableId = addr w ↔ ind = some (ident w))

variable {old s r t u : St} {addr : Bytes → Nat} {gs : List Raw} {ts : Tokens}
  {ind : Option Nat} {steps : List Tactic} {x : Statement} {f : Radix.Table}

private theorem Tactics.Choice.directive {v} (choice : Choice addr ts ind v)
    (eq : r.regs R.variableId = v) : ∃ pick, Climb.Directive addr r pick ∧ pick.map ident = ind := by
  cases choice with
  | direct => exact ⟨none,eq,rfl⟩
  | induction live => exact ⟨some _,⟨live,eq⟩,rfl⟩

private theorem Tactics.Prepared.output (pre : Prepared old addr s ts ind steps)
    (init : Radix.Initialized addr s r) (fr : Climb.Across r t (fun _ _ => 0) f)
    (result : Climb.Result addr t f x ind) : Climb.Output addr t f x ind steps := by
  have first := init.first.trans pre.regs.out
  have idx := fr.indices.trans init.indices
  have lim := init.inv.layout.first
  refine ⟨result,?_,?_,fr.first.trans first,idx.trans pre.indices,pre.mem.bound,?_,?_⟩
  · exact (fr.script _ (by decide) (by omega)).trans (init.count.trans pre.regs.count)
  · apply At_frame pre.mem.triples
    intro i lo hi
    rw [pack_length] at hi
    exact (fr.script i (by omega) (by omega)).trans (init.keep i (by omega) (by omega))
  · rw [idx,← pre.regs.count]; exact pre.width_bound
  · intro w live
    rw [fr.variableId,init.variableId]
    exact pre.selected live

/-- No good-token list is part of the hypotheses. The root's zero test
forces complete consumption of the raw tape, and every parsed name is a
live dictionary entry. The proof instantiates the radix call contract
with `Radix.total`, including both arena-exhaustion rejection paths. -/
theorem Tactics.Prepared.formula_raw (pre : Prepared old addr s ts ind steps)
    (cells : At old.mem 2600000 (gs.map (Raw.word addr) ++ [0]))
    (valid : ∀ a ∈ gs, a.Valid addr) (len : gs.length ≤ 262144) (pass : ¬Rejected B.begin_frame s) :
    ∃ goal claim t f, Run B.begin_frame s B.parsed t ∧ gs = goal.map Raw.good ∧
      Formula 129 .outer .loose goal claim [] ∧ (∀ k, ind = some k → admissible k claim = true) ∧
      Climb.Output addr t f claim ind steps := by
  obtain ⟨r,start,init⟩ := Radix.begin_run pre
  obtain ⟨pick,sel,eq⟩ := pre.choice.directive init.variableId
  have tape : Tape r.mem addr 2600000 (2600000 + gs.length) gs := by
    refine ⟨At_frame cells ?_,valid,by decide,by omega,rfl⟩
    intro i lo hi
    simp only [List.length_append,List.length_map,List.length_singleton] at hi
    exact (init.keep i (by omega) (by omega)).trans (pre.mem.tokens lo (by omega))
  let C : Climb.Context addr := ⟨old.mem,pre.mem.dict,Radix.total addr⟩
  obtain ⟨t,f,goal,claim,run,strict,parsed,allowed,fr,result⟩ := Climb.read_formula C
    ⟨init.inv,init.key⟩ sel init.mode init.found tape (noReject pass start)
  rw [eq] at allowed result
  exact ⟨goal,claim,t,f,start.trans run,strict,parsed,allowed,pre.output init fr result⟩

theorem Tactics.Prepared.formula (pre : Prepared old addr s ts ind steps)
    (streams : Streams old addr gs (ts.map Raw.good)) (pass : ¬Rejected B.begin_frame s) :
    ∃ goal claim t f, Run B.begin_frame s B.parsed t ∧ gs = goal.map Raw.good ∧
      Formula 129 .outer .loose goal claim [] ∧ (∀ k, ind = some k → admissible k claim = true) ∧
      Climb.Output addr t f claim ind steps :=
  pre.formula_raw streams.goal (fun a ha => streams.valid a (List.mem_append_left _ ha))
    (by have := streams.length; omega) pass

/-- No assumed verdict. Syntax errors (including unused punctuation or a
bad numeral anywhere) force a concrete nonzero-status, zero-length halt.
The alternatives need not be exclusive if a later stage rejects. -/
theorem Tactics.Prepared.formula_or_reject (pre : Prepared old addr s ts ind steps)
    (streams : Streams old addr gs (ts.map Raw.good)) :
    Rejected B.begin_frame s ∨
      ∃ goal claim t f, Run B.begin_frame s B.parsed t ∧ gs = goal.map Raw.good ∧
        Formula 129 .outer .loose goal claim [] ∧ (∀ k, ind = some k → admissible k claim = true) ∧
        Climb.Output addr t f claim ind steps := by
  by_cases fail : Rejected B.begin_frame s
  · exact .inl fail
  exact .inr (pre.formula streams fail)

/-- An unused mark or the deferred bad-number sentinel forces an actual
halt, even if an otherwise valid formula precedes it. -/
theorem Tactics.Prepared.reject_bad_goal (pre : Prepared old addr s ts ind steps)
    (streams : Streams old addr gs (ts.map Raw.good)) {v} (bad : Raw.bad v ∈ gs) :
    Rejected B.begin_frame s := by
  rcases pre.formula_or_reject streams with fail | ⟨goal,_,_,_,_,strict,_⟩
  · exact fail
  rw [strict] at bad
  obtain ⟨_,_,impossible⟩ := List.mem_map.mp bad
  contradiction

/-- The grammar's depth, scope and full-consumption checks are necessary
even when the goal has only strict tokens. -/
theorem Tactics.Prepared.reject_statement (pre : Prepared old addr s ts ind steps) {goal : Tokens}
    (streams : Streams old addr (goal.map Raw.good) (ts.map Raw.good))
    (bad : LogicSource.statement goal = none) : Rejected B.begin_frame s := by
  rcases pre.formula_or_reject streams with fail | ⟨xs,_,_,_,_,strict,parsed,_⟩
  · exact fail
  have eq := (List.map_inj_right (f := Raw.good) fun _ _ => Raw.good.inj).mp strict
  rw [eq,LogicSource.statement_iff.mpr parsed] at bad
  contradiction

/-- Semantic inversion on the actual success path, leaving its unexecuted
suffix at `parsed` with the very same final state. -/
theorem Tactics.Prepared.formula_success (pre : Prepared old addr s ts ind steps)
    (streams : Streams old addr gs (ts.map Raw.good)) (ok : Success B.begin_frame s u) :
    ∃ goal claim t f, Run B.begin_frame s B.parsed t ∧ gs = goal.map Raw.good ∧
      Formula 129 .outer .loose goal claim [] ∧ (∀ k, ind = some k → admissible k claim = true) ∧
      Climb.Output addr t f claim ind steps ∧ Success B.parsed t u := by
  obtain ⟨goal,claim,t,f,run,strict,parsed,allowed,out⟩ :=
    pre.formula streams (fun bad => bad.incompatible ok)
  exact ⟨goal,claim,t,f,run,strict,parsed,allowed,out,ok.after run⟩

end FormLang.Stage2.LogicParserGuest
