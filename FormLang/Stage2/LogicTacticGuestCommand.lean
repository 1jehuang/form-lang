import FormLang.Stage2.LogicTacticGuestState

/-!
# Recover the maximal command at the current token

The only hypothesis beyond the inductive machine invariant is that we have
not found a rejecting execution. The outer theorem discharges this by case
analysis, so that malformed streams get actual paths to the error exits.
The delimiter following a non-indexed command is tested *after* emission.
-/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open LogicSource (Bytes Tokens Command encode keywordKey)
open LogicCheck (Tactic)

variable {old s : St} {addr : Bytes → Nat} {stop v tag : Nat} {pre : List Tactic}
  {names next : List Bytes} {xs : List Raw} {w : Bytes} {cmd : Tokens} {t : Tactic}

def Boundary (xs : List Raw) := xs = [] ∨ ∃ rest, xs = .good .semi :: rest

namespace Machine

theorem boundary (h : Machine old addr stop v pre names xs s) :
    Boundary xs ↔ Delimiter (word s) := by
  constructor
  · rintro (rfl | ⟨rest, rfl⟩)
    · exact .inr h.tape.zero
    · exact .inl h.tape.head
  · rintro (semi | zero)
    · exact .inr (h.tape.semi h.mem.dict semi)
    · exact .inl (h.tape.ended zero)

theorem key (h : Machine old addr stop v pre names (.good (.name w) :: xs) s) :
    Tactics.key s = keywordKey w := by
  unfold Tactics.key
  rw [show word s = addr w from h.tape.head]
  exact h.mem.key h.tape.live

theorem dispatch (h : Machine old addr stop v pre names (.good (.name w) :: xs) s)
    (room : pre.length < 8192) (mn : Mnemonic w tag) : Run B.tactic s B.arguments (Tactics.ask s tag) :=
  ask_run (h.regs.count ▸ room) (h.tape.bound h.mem.dict) (by rw [h.key]; exact mn.dispatch_eq)

private theorem first (h : Machine old addr stop v pre names xs s)
    (pass : ¬Rejected B.arguments s) (op : TakesA s) :
    ∃ n rest, xs = .good (.number n) :: rest ∧ ¬Rejected afterA (Tactics.readA s) := by
  have num := readA_guard h.pending pass op
  obtain ⟨n, rest, eq⟩ := h.tape.number h.mem.dict num
  exact ⟨n, rest, eq, noReject pass (readA_run op num)⟩

private theorem indexed (h : Machine old addr stop v pre names xs s)
    (pass : ¬Rejected B.index_argument s) :
    ∃ w rest, xs = .good (.name w) :: rest ∧
      (s.regs R.tag = 6 → w ∉ names) ∧ (s.regs R.tag = 7 → w ∈ names) := by
  obtain ⟨ge, delim⟩ := readName_guard h.pending pass
  have live := noReject pass (readName_run ge delim)
  obtain ⟨w, rest, rfl⟩ := h.tape.name ge
  refine ⟨w, rest, rfl, fun six => ?_, fun seven => ?_⟩
  · exact position_zero.mp (h.index.symm.trans (fresh_guard h.readName.pending live six))
  · by_cases present : w ∈ names
    · exact present
    exact False.elim (earlier_guard h.readName.pending live seven (h.index.trans (position_zero.mpr present)))

/-- Every opcode hit consumes its arguments, with no prior grammar hypothesis.
The unconsumed suffix may still be rejected, e.g. when not delimited. -/
theorem recognize (h : Machine old addr stop v pre names xs s) (pass : ¬Rejected B.tactic s) :
    pre.length < 8192 ∧ ∃ cmd t next rest,
      xs = cmd.map Raw.good ++ rest ∧ Command names cmd t next := by
  obtain ⟨room, ge, tag, hit⟩ := ask_guards h.pending pass
  refine ⟨by rw [← h.regs.count]; exact room, ?_⟩
  obtain ⟨w, tail, rfl⟩ := h.tape.name ge
  have live := noReject pass (ask_run room ge hit)
  rw [h.key] at hit
  have arg := h.ask tag
  cases (mnemonic_iff (h.mem.dict.id h.tape.live)).mp hit with
  | intro => exact ⟨_, _, _, tail, rfl, .intro⟩
  | split => exact ⟨_, _, _, tail, rfl, .split⟩
  | exact =>
    obtain ⟨n, rest, rfl, _⟩ := arg.first live (show 2 ≤ 2 ∧ 2 ≠ 6 by decide)
    exact ⟨_, _, _, rest, rfl, .exact (h := n)⟩
  | apply =>
    obtain ⟨n, rest, rfl, _⟩ := arg.first live (show 2 ≤ 3 ∧ 3 ≠ 6 by decide)
    exact ⟨_, _, _, rest, rfl, .apply (h := n)⟩
  | cases =>
    obtain ⟨n, rest, rfl, _⟩ := arg.first live (show 2 ≤ 4 ∧ 4 ≠ 6 by decide)
    exact ⟨_, _, _, rest, rfl, .cases (h := n)⟩
  | mp =>
    obtain ⟨n, rest, rfl, more⟩ := arg.first live (show 2 ≤ 5 ∧ 5 ≠ 6 by decide)
    have num := readB_guard arg.readA.pending more rfl
    obtain ⟨k, tail, rfl⟩ := arg.readA.tape.number h.mem.dict num
    exact ⟨_, _, _, tail, rfl, .mp (h := n) (k := k)⟩
  | generalize =>
    obtain ⟨name, rest, rfl, fresh, _⟩ := arg.clearArgs.indexed (noReject live (generalize_run rfl))
    exact ⟨_, _, _, rest, rfl, .generalize (fresh rfl)⟩
  | atIndex =>
    obtain ⟨n, rest, rfl, more⟩ := arg.first live (show 2 ≤ 7 ∧ 7 ≠ 6 by decide)
    obtain ⟨name, tail, rfl, _, earlier⟩ := arg.readA.indexed (noReject more (at_run rfl))
    exact ⟨_, _, _, tail, rfl, .atIndex (h := n) (earlier rfl)⟩

private theorem resolve (h : Machine old addr stop v pre names (.good (.name w) :: xs) s)
    (ready : ¬Rejected B.index_argument s ∨ Boundary xs) :
    Run B.index_argument s B.resolve_index (Tactics.readName s) := by
  apply readName_run (h.tape.bound h.mem.dict)
  exact ready.elim (fun pass => (readName_guard h.pending pass).2) h.readName.boundary.mp

private theorem pair (tag : Nat) {a b h k : Nat} (ha : a = h) (hb : b = k) :
    [tag, a, b] = [tag, h, k] := by rw [ha, hb]

/-- Construct the actual prefix for each grammar command. The last two
cases also check *before* modifying a trie slot that the arguments end
at a delimiter. For the forward direction `Boundary xs` suffices. -/
theorem command (h : Machine old addr stop v pre names (cmd.map Raw.good ++ xs) s)
    (room : pre.length < 8192) (c : Command names cmd t next)
    (ready : ¬Rejected B.tactic s ∨ Boundary xs) :
    ∃ u, Run B.tactic s B.emit_step u ∧ Machine old addr stop v pre next xs u ∧
      [u.regs R.tag, u.regs R.a, u.regs R.b] = encode t := by
  cases c with
  | intro =>
    exact ⟨_, (h.dispatch room .intro).trans (simple_run (show 0 < 2 by decide)),
      (h.ask 0).clearArgs, rfl⟩
  | split =>
    exact ⟨_, (h.dispatch room .split).trans (simple_run (show 1 < 2 by decide)),
      (h.ask 1).clearArgs, rfl⟩
  | exact =>
    have arg := h.ask 2
    have r := (h.dispatch room .exact).trans
      (readA_run (show 2 ≤ 2 ∧ 2 ≠ 6 by decide) arg.tape.numeral)
    exact ⟨_, r.trans (unary_run (show 2 ≠ 7 by decide) (show 2 ≠ 5 by decide)),
      arg.readA, congrArg (fun a => [2, a, 0]) arg.tape.number_value⟩
  | apply =>
    have arg := h.ask 3
    have r := (h.dispatch room .apply).trans
      (readA_run (show 2 ≤ 3 ∧ 3 ≠ 6 by decide) arg.tape.numeral)
    exact ⟨_, r.trans (unary_run (show 3 ≠ 7 by decide) (show 3 ≠ 5 by decide)),
      arg.readA, congrArg (fun a => [3, a, 0]) arg.tape.number_value⟩
  | cases =>
    have arg := h.ask 4
    have r := (h.dispatch room .cases).trans
      (readA_run (show 2 ≤ 4 ∧ 4 ≠ 6 by decide) arg.tape.numeral)
    exact ⟨_, r.trans (unary_run (show 4 ≠ 7 by decide) (show 4 ≠ 5 by decide)),
      arg.readA, congrArg (fun a => [4, a, 0]) arg.tape.number_value⟩
  | mp =>
    have arg := h.ask 5
    have r := (h.dispatch room .mp).trans
      (readA_run (show 2 ≤ 5 ∧ 5 ≠ 6 by decide) arg.tape.numeral)
    refine ⟨_, r.trans (readB_run rfl arg.readA.tape.numeral), arg.readA.readB, ?_⟩
    exact pair 5 arg.tape.number_value arg.readA.tape.number_value
  | generalize fresh =>
    have arg := (h.ask 6).clearArgs
    have ask := (h.dispatch room .generalize).trans (generalize_run rfl)
    have r := ask.trans (arg.resolve (ready.imp_left (fun pass => noReject pass ask)))
    have zero := arg.index.trans (position_zero.mpr fresh)
    exact ⟨_, r.trans (fresh_run rfl zero), arg.readName.insert arg.tape.live arg.tape.head fresh,
      congrArg (fun i => [6, 0, i+1]) arg.regs.indices⟩
  | atIndex earlier =>
    have arg := h.ask 7
    have ask := ((h.dispatch room .atIndex).trans
      (readA_run (show 2 ≤ 7 ∧ 7 ≠ 6 by decide) arg.tape.numeral)).trans (at_run rfl)
    have r := ask.trans (arg.readA.resolve (ready.imp_left (fun pass => noReject pass ask)))
    have value := arg.readA.index.trans (ite_eq_left earlier)
    exact ⟨_, r.trans (earlier_run rfl (value ▸ Nat.succ_ne_zero _)), arg.readA.readName.lookup,
      pair 7 arg.tape.number_value value⟩

end Machine
end FormLang.Stage2.LogicParserGuest.Tactics
