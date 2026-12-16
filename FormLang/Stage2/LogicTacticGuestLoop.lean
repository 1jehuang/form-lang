import FormLang.Stage2.LogicTacticGuestCommand

/-!
# Slot 12: the three stores and the tactic loop

The forward induction uses the source grammar and a step-count bound.
The reverse induction consumes *raw* words and obtains both from the path.
It neither assumes that a suffix parses nor rules out bad words on entry.
-/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open LogicSource (Bytes Tokens ascii Command Steps)
open LogicCheck (Tactic)

abbrev afterWrite := B.emit_step.drop 5

theorem emit_run (s : St) : Run B.emit_step s afterWrite (emit s) := by
  unfold emit put3
  rw [Nat.add_assoc (s.regs R.out) 524288 1, Nat.add_assoc (s.regs R.out) 524288 2]
  exact .store (.store (.store (.assign (.assign .refl))))

variable {old s u : St} {addr : Bytes → Nat} {stop v : Nat} {pre steps : List Tactic}
  {names next : List Bytes} {xs : List Raw} {cmd ts : Tokens} {t : Tactic}

private theorem finish_run (zero : word s = 0) : Run afterWrite s B.begin_frame s :=
  .yes (decide_eq_true zero) .refl

private theorem continue_run (semi : word s = 59) : Run afterWrite s B.tactic (shift s) :=
  .no (decide_eq_false (show word s ≠ 0 by omega))
    (.no (decide_eq_false (fun ne => ne semi)) (.assign (.jump .refl)))

private theorem emit_guard (pending : Pending s) (pass : ¬Rejected afterWrite s) :
    Delimiter (word s) := by
  by_cases zero : word s = 0
  · exact .inr zero
  by_cases semi : word s = 59
  · exact .inl semi
  exact False.elim (pass (.stop pending (.no (decide_eq_false zero) (.yes (decide_eq_true semi) .refl))))

/-- Spellings actually introduced, not a guessed dictionary or just its size.
In a command the only adjacent pair of names is `generalize NAME`. -/
def declarations : Tokens → List Bytes
  | .name op :: .name w :: ts =>
    if op = ascii "generalize" then w :: declarations ts else declarations ts
  | _ :: ts => declarations ts
  | [] => []

private theorem last_names (c : Command names cmd t next) :
    names ++ declarations cmd = next := by
  cases c <;> simp [declarations]

private theorem more_names (c : Command names cmd t next) :
    names ++ declarations (cmd ++ .semi :: ts) = next ++ declarations ts := by
  cases c <;> simp [declarations]

def width (steps : List Tactic) :=
  (steps.filter (fun t => match t with | .generalize _ => true | _ => false)).length

theorem declarations_width (parsed : Steps names ts steps) :
    (declarations ts).length = width steps := by
  induction parsed with
  | last c => cases c <;> rfl
  | more c _ ih =>
    unfold width at *
    cases c <;> simp [declarations, ih]

/-- State just before the formula-frame header is written. -/
def Finished (old : St) (addr : Bytes → Nat) (stop v : Nat) (pre : List Tactic)
    (names : List Bytes) (s : St) (ts : Tokens) (steps : List Tactic) :=
  ∃ u, Run B.tactic s B.begin_frame u ∧
    Machine old addr stop v (pre ++ steps) (names ++ declarations ts) [] u

private theorem finish_last (c : Command names cmd t next) (run : Run B.tactic s afterWrite u)
    (post : Machine old addr stop v (pre ++ [t]) next [] u) :
    Finished old addr stop v pre names s cmd [t] := by
  refine ⟨u, run.trans (finish_run post.tape.zero), ?_⟩
  rw [last_names c]; exact post

private theorem finish_more (c : Command names cmd t next) (run : Run B.tactic s B.tactic u)
    (tail : Finished old addr stop v (pre ++ [t]) next u ts steps) :
    Finished old addr stop v pre names s (cmd ++ .semi :: ts) (t :: steps) := by
  obtain ⟨final, path, state⟩ := tail
  rw [List.append_assoc, List.singleton_append] at state
  refine ⟨_, run.trans path, ?_⟩
  rw [more_names c]; exact state

namespace Machine

/-- Pass the delimiter check, even on the non-indexed branch where it
occurs after all three stores. `xs` is the still unconsumed suffix. -/
theorem advance (h : Machine old addr stop v pre names (cmd.map Raw.good ++ xs) s)
    (room : pre.length < 8192) (c : Command names cmd t next)
    (ready : ¬Rejected B.tactic s ∨ Boundary xs) :
    ∃ u, Run B.tactic s afterWrite u ∧ Machine old addr stop v (pre ++ [t]) next xs u ∧
      Boundary xs := by
  obtain ⟨u, run, m, words⟩ := h.command room c ready
  have path := run.trans (emit_run u)
  have post := m.emit room words
  exact ⟨_, path, post, ready.elim
    (fun pass => post.boundary.mpr (emit_guard post.pending (noReject pass path))) id⟩

/-- Any bounded valid suffix actually runs. This does not assume the
subsequent formula pass succeeds, or even that it terminates. -/
theorem execute (h : Machine old addr stop v pre names (ts.map Raw.good) s)
    (parsed : Steps names ts steps) (count : pre.length + steps.length ≤ 8192) :
    Finished old addr stop v pre names s ts steps := by
  induction parsed generalizing pre s with
  | last c =>
    rw [List.length_singleton] at count
    rw [← List.append_nil (List.map Raw.good _)] at h
    obtain ⟨_, run, post, _⟩ := h.advance count c (.inr (.inl rfl))
    exact finish_last c run post
  | more c _ ih =>
    rw [List.length_cons] at count
    rw [List.map_append, List.map_cons] at h
    obtain ⟨_, run, post, _⟩ := h.advance (by omega) c (.inr (.inr ⟨_, rfl⟩))
    have path := run.trans (continue_run post.tape.head)
    exact finish_more c path (ih post.shift (by rw [List.length_append, List.length_singleton]; omega))

/-- On a path not rejected, consume the *entire* raw script through the
first zero. The tape invariant identifies this with the lexer terminator. -/
theorem recover (h : Machine old addr stop v pre names xs s) (pass : ¬Rejected B.tactic s) :
    ∃ ts steps, xs = ts.map Raw.good ∧ Steps names ts steps ∧
      Finished old addr stop v pre names s ts steps := by
  generalize count : xs.length = n
  induction n using Nat.strongRecOn generalizing xs s names pre with
  | ind n ih =>
    obtain ⟨room, cmd, t, next, rest, rfl, c⟩ := h.recognize pass
    obtain ⟨u, run, post, endOf⟩ := h.advance room c (.inl pass)
    rcases endOf with rfl | ⟨tail, rfl⟩
    · exact ⟨cmd, [t], List.append_nil _, .last c, finish_last c run post⟩
    · have path := run.trans (continue_run post.tape.head)
      rw [List.length_append, List.length_cons] at count
      obtain ⟨ts, steps, eq, parsed, done⟩ :=
        ih tail.length (by omega) post.shift (noReject pass path) rfl
      exact ⟨cmd ++ .semi :: ts, t :: steps, by rw [List.map_append, List.map_cons, eq],
        .more c parsed, finish_more c path done⟩

end Machine
end FormLang.Stage2.LogicParserGuest.Tactics
