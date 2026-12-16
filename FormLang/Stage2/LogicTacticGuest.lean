import FormLang.Stage2.LogicTacticGuestPrefix
import FormLang.Stage2.LogicParserGuestRaw

/-!
# Slot 12, from the lexer streams to `begin`

`Streams.tactic_outcome` needs no verdict. For every physical pair of raw
lexer streams it constructs a rejecting path for a malformed script or a
prefix ending at the start of the frame builder for a valid one. The goal
stream may still be malformed. These results concern tactic syntax and
numbering, not logical validity or the later checker's ancestry test.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Tokens ascii ident tactics_iff)
open LogicCheck (Tactic)

namespace Tactics

/-- Relate the physical induction register to a full source spelling. -/
inductive Choice (addr : Bytes → Nat) : Tokens → Option Nat → Nat → Prop where
  | direct {ts} : Choice addr ts none 0
  | induction {w ts} : addr w ≠ 0 →
      Choice addr (.name (ascii "induction") :: .name w :: .semi :: ts) (some (ident w)) (addr w)

/-- Exact `begin` handoff. `mem` includes `triples`, `frame`, `tokens`,
`key`, `root`, `issued`, `pending`. `regs` gives the count, next output
pointer, number of issued indices and the untouched-register frame. -/
structure Prepared (old : St) (addr : Bytes → Nat) (s : St) (ts : Tokens)
    (ind : Option Nat) (steps : List Tactic) : Prop extends
    Machine old addr (old.regs R.tok + ts.length) (s.regs R.variableId)
      steps (declarations ts) [] s where
  proof : LogicSource.Proof ts ind steps
  choice : Choice addr ts ind (s.regs R.variableId)
  indices : s.regs R.indices = width steps

variable {old s : St} {addr : Bytes → Nat} {ts : Tokens} {steps : List Tactic} {ind : Option Nat}

theorem Prepared.tok (post : Prepared old addr s ts ind steps) :
    s.regs R.tok = old.regs R.tok + ts.length := post.tape.endAt

theorem Prepared.width_bound (post : Prepared old addr s ts ind steps) :
    s.regs R.indices ≤ s.regs R.n := by
  rw [post.indices, post.regs.count]
  exact List.length_filter_le _ _

theorem Prepared.parsed (post : Prepared old addr s ts ind steps) :
    LogicSource.tactics ts = some (ind, steps) := tactics_iff.mpr ⟨post.proof, post.mem.bound⟩

theorem Prepared.selected (post : Prepared old addr s ts ind steps) {w : Bytes} (live : addr w ≠ 0) :
    s.regs R.variableId = addr w ↔ ind = some (ident w) := by
  generalize eq : s.regs R.variableId = v
  have sel := post.choice
  rw [eq] at sel
  cases sel with
  | direct => simp [Ne.symm live]
  | induction hw =>
    rw [post.mem.dict.inj hw live, Option.some.injEq,
      LogicSource.ident_inj (post.mem.dict.id hw) (post.mem.dict.id live)]

end Tactics
open Tactics

variable {s u : St} {addr : Bytes → Nat} {gs xs : List Raw} {ts : Tokens}
  {steps : List Tactic} {ind : Option Nat}

/-- All syntax accepted by the bounded executable specification reaches
`begin`, independently of whether the next pass will accept the goal. -/
theorem Streams.execute_tactics (streams : Streams s addr gs (ts.map Raw.good))
    (ok : LogicSource.tactics ts = some (ind, steps)) :
    ∃ t, Run B.streams s B.begin_frame t ∧ Prepared s addr t ts ind steps := by
  obtain ⟨parsed, bound⟩ := tactics_iff.mp ok
  obtain ⟨start, m⟩ := init_run streams
  rw [List.length_map] at m
  cases parsed with
  | direct proof =>
    obtain ⟨op, tail, rfl, other⟩ := not_induction proof
    obtain ⟨t, run, state⟩ := m.execute proof (by simpa using bound)
    refine ⟨t, (start.trans (m.plain other)).trans run,
      ⟨?_, .direct proof, ?_, state.regs.indices.trans (declarations_width proof)⟩⟩
    · rw [state.regs.variableId]; exact state
    · rw [state.regs.variableId]; exact .direct
  | induction proof =>
    obtain ⟨t, run, state⟩ := m.directive.execute proof (by simpa using bound)
    refine ⟨t, (start.trans m.induction_run).trans run,
      ⟨?_, .induction proof, ?_, state.regs.indices.trans (declarations_width proof)⟩⟩
    · rw [state.regs.variableId]; exact state
    · rw [state.regs.variableId]; exact .induction m.tape.tail.live

/-- The script half of the lexer output is strictly consumed, including
any deferred errors. No parser success predicate occurs in `Streams`. -/
theorem Streams.tactic_syntax (streams : Streams s addr gs xs) (pass : ¬Rejected B.streams s) :
    ∃ ts ind steps, xs = ts.map Raw.good ∧ LogicSource.tactics ts = some (ind, steps) := by
  obtain ⟨start, m⟩ := init_run streams
  rcases m.preamble (noReject pass start) with plain | ⟨w, rest, rfl, directive⟩
  · obtain ⟨ts, steps, eq, proof, _, _, state⟩ := m.recover (noReject pass (start.trans plain))
    exact ⟨ts, none, steps, eq, tactics_iff.mpr ⟨.direct proof, state.mem.bound⟩⟩
  · obtain ⟨ts, steps, eq, proof, _, _, state⟩ :=
      m.directive.recover (noReject pass (start.trans directive))
    refine ⟨.name (ascii "induction") :: .name w :: .semi :: ts, some (ident w), steps, ?_,
      tactics_iff.mpr ⟨.induction proof, state.mem.bound⟩⟩
    rw [eq]; rfl

def Tactics.WellFormed (xs : List Raw) : Prop :=
  ∃ ts ind steps, xs = ts.map Raw.good ∧ LogicSource.tactics ts = some (ind, steps)

theorem Streams.reject_tactics (streams : Streams s addr gs xs) (bad : ¬WellFormed xs) :
    Rejected B.streams s := by
  by_cases fail : Rejected B.streams s
  · exact fail
  · exact False.elim (bad (streams.tactic_syntax fail))

/-- In particular, this applies to the `127` bad-number sentinel even
when it occurs after an otherwise valid final command. -/
theorem Streams.reject_bad (streams : Streams s addr gs xs) {b : Nat} (bad : .bad b ∈ xs) :
    Rejected B.streams s := by
  apply streams.reject_tactics
  rintro ⟨ts, _, _, rfl, _⟩
  obtain ⟨_, _, impossible⟩ := List.mem_map.mp bad
  cases impossible

/-- Classification is by the input grammar alone. In the first branch
length is still zero; scratch writes to unpublished triples are permitted. -/
theorem Streams.tactic_outcome (streams : Streams s addr gs xs) :
    (¬WellFormed xs ∧ Rejected B.streams s) ∨
    ∃ t ts ind steps, Run B.streams s B.begin_frame t ∧ xs = ts.map Raw.good ∧
      Prepared s addr t ts ind steps := by
  by_cases valid : WellFormed xs
  · obtain ⟨ts, ind, steps, rfl, ok⟩ := valid
    obtain ⟨t, run, post⟩ := streams.execute_tactics ok
    exact .inr ⟨t, ts, ind, steps, run, rfl, post⟩
  · exact .inl ⟨valid, streams.reject_tactics valid⟩

/-- Split a successful full run at the checked script boundary, keeping
the *same* terminal state for all subsequent statement passes. -/
theorem Streams.tactics (streams : Streams s addr gs xs) (ok : Success B.streams s u) :
    ∃ t ts ind steps, Run B.streams s B.begin_frame t ∧ Success B.begin_frame t u ∧
      xs = ts.map Raw.good ∧ LogicSource.tactics ts = some (ind, steps) ∧
      Prepared s addr t ts ind steps := by
  rcases streams.tactic_outcome with ⟨_, bad⟩ | ⟨t, ts, ind, steps, run, eq, post⟩
  · exact False.elim (bad.incompatible ok)
  · exact ⟨_, _, _, _, run, ok.after run, eq, post.parsed, post⟩

theorem Streams.tactics_bytes (streams : Streams s addr gs xs) {cs : Bytes}
    (lex : RawLex cs xs) (ok : Success B.streams s u) :
    ∃ t ts ind steps, Run B.streams s B.begin_frame t ∧ Success B.begin_frame t u ∧
      LogicSource.lex cs = some ts ∧ LogicSource.tactics ts = some (ind, steps) ∧
      Prepared s addr t ts ind steps := by
  obtain ⟨t, ts, ind, steps, run, rest, eq, parsed, post⟩ := streams.tactics ok
  exact ⟨_, _, _, _, run, rest, lex.iff.mpr eq, parsed, post⟩

end FormLang.Stage2.LogicParserGuest
