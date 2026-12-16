import FormLang.Stage2.LogicTacticGuestLoop

/-! The optional `induction NAME;` preamble selects a *trie address*,
not a keyword key or a new eigenvariable index. It emits no proof step. -/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open LogicSource (Bytes Tokens ascii ident keywordKey_iff Keyword Steps)
open LogicCheck (Tactic)

/-- Exact state at the stream boundary, including the final zero word.
The separator load uses the memory *after* that store. -/
def reset (s : St) : St :=
  let t := store s (s.regs R.tok) 0
  setReg t R.tok (t.mem 5001)

theorem reset_run (s : St) : Run B.end_text s B.streams (reset s) :=
  .store (.assign .refl)

theorem missing_separator {s : St} (zero : (reset s).regs R.tok = 0) (pending : Pending (reset s)) :
    Rejected B.end_text s :=
  .stop pending ((reset_run s).trans (.yes (decide_eq_true zero) .refl))

abbrev checkHead := B.end_text.drop 7
abbrev checkInduction := B.end_text.drop 9

variable {s old : St} {addr : Bytes → Nat} {stop : Nat} {gs xs : List Raw}
  {w : Bytes} {ts : Tokens} {steps : List Tactic}

theorem init_run (h : Streams s addr gs xs) :
    Run B.streams s checkHead (initRegs s) ∧
    Machine s addr (s.regs R.tok + xs.length) 0 [] [] xs (initRegs s) := by
  have tok := h.tok
  have len := h.length
  have live : s.regs R.tok ≠ 0 := by omega
  refine ⟨.no (decide_eq_false live) (.assign (.assign (.assign (.assign .refl)))),
    .start h.dict h.status ⟨?_, ?_, by omega, by omega, rfl⟩⟩
  · rw [tok]; exact h.script
  · exact fun x hx => h.valid x (List.mem_append_right _ hx)

theorem not_induction (parsed : Steps [] ts steps) :
    ∃ w tail, ts = .name w :: tail ∧ w ≠ ascii "induction" := by
  cases parsed with
  | last c | more c _ => cases c <;> exact ⟨_, _, rfl, by decide⟩

namespace Machine

private theorem first_key (h : Machine old addr stop 0 [] [] (.good (.name w) :: xs) s) :
    Tactics.key s = 7628415720419391470 ↔ w = ascii "induction" := by
  rw [h.key, keywordKey_iff (h.mem.dict.id h.tape.live) Keyword.induction]

theorem plain (h : Machine old addr stop 0 [] [] (.good (.name w) :: xs) s)
    (other : w ≠ ascii "induction") : Run checkHead s B.tactic s :=
  .no (decide_eq_false (Nat.not_lt.mpr (h.tape.bound h.mem.dict)))
    (.yes (decide_eq_true (mt h.first_key.mp other)) .refl)

private theorem prefix_run (h : Machine old addr stop 0 [] []
    (.good (.name (ascii "induction")) :: xs) s) : Run checkHead s checkInduction s :=
  .no (decide_eq_false (Nat.not_lt.mpr (h.tape.bound h.mem.dict)))
    (.no (decide_eq_false (fun ne => ne (h.first_key.mpr rfl))) .refl)

theorem induction_run (h : Machine old addr stop 0 [] []
    (.good (.name (ascii "induction")) :: .good (.name w) :: .good .semi :: xs) s) :
    Run checkHead s B.tactic (Tactics.directive s) :=
  h.prefix_run.trans (.assign (.no (decide_eq_false (Nat.not_lt.mpr (h.tape.tail.bound h.mem.dict)))
    (.no (decide_eq_false (fun ne => ne h.tape.tail.tail.head)) (.assign (.label .refl)))))

private theorem induction_guard (h : Machine old addr stop 0 [] []
    (.good (.name (ascii "induction")) :: xs) s) (pass : ¬Rejected checkHead s) :
    ∃ w tail, xs = .good (.name w) :: .good .semi :: tail := by
  have live := noReject pass h.prefix_run
  let t := setReg s R.variableId (s.mem (s.regs R.tok+1))
  have pending : Pending t := h.pending
  by_cases lo : s.mem (s.regs R.tok+1) < 3000000
  · exact False.elim (live (.stop pending (.assign (.yes (decide_eq_true lo) .refl))))
  obtain ⟨w, rest, rfl⟩ := h.tape.tail.name (Nat.le_of_not_gt lo)
  by_cases semi : s.mem (s.regs R.tok+2) = 59
  · obtain ⟨tail, rfl⟩ := h.tape.tail.tail.semi h.mem.dict semi
    exact ⟨w, tail, rfl⟩
  exact False.elim (live (.stop pending (.assign (.no (decide_eq_false lo)
    (.yes (decide_eq_true semi) .refl)))))

/-- On success the first word is a name. Only an exact match for the
`induction` spelling weakens the command list by a three-token prefix. -/
theorem preamble (h : Machine old addr stop 0 [] [] xs s) (pass : ¬Rejected checkHead s) :
    Run checkHead s B.tactic s ∨ ∃ w tail,
      xs = .good (.name (ascii "induction")) :: .good (.name w) :: .good .semi :: tail ∧
      Run checkHead s B.tactic (Tactics.directive s) := by
  by_cases lo : word s < 3000000
  · exact False.elim (pass (.stop h.pending (.yes (decide_eq_true lo) .refl)))
  obtain ⟨w, rest, rfl⟩ := h.tape.name (Nat.le_of_not_gt lo)
  by_cases eq : w = ascii "induction"
  · subst w
    obtain ⟨v, tail, rfl⟩ := h.induction_guard pass
    exact .inr ⟨v, tail, rfl, h.induction_run⟩
  exact .inl (h.plain eq)

end Machine
end FormLang.Stage2.LogicParserGuest.Tactics
