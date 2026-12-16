import FormLang.Stage2.LogicFormulaGuestCore

/-!
# Slot 12: the forward scan of `Holds[...]`

The scanner starts on the opening bracket. Only the first name can trigger
`[5004] = 1`. A later match takes `repeated`, even when the first name was
different. We retain the physical positions of all names for the subsequent
backwards walk, without imposing a grammar on the unconsumed raw suffix.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb.Ledger
open LogicSource (Bytes Tokens ident)
open Radix Tactics

structure Cell (addr : Names) (m : RAM) (i : Nat) (w : Bytes) : Prop where
  lo : 2600000 ≤ i
  hi : i < 3000000
  read : m i = addr w
  live : addr w ≠ 0

/-- A nonempty range. `i` addresses its first name and `j` the closing `]`.
The only intervening words are commas, so the stride is exactly two. -/
inductive Span (addr : Names) (m : RAM) : Nat → Nat → List Bytes → Prop where
  | last {i w} : Cell addr m i w → Span addr m i (i+1) [w]
  | more {i j w ws} : Cell addr m i w → Span addr m (i+2) j ws →
      Span addr m i j (w :: ws)

variable {addr : Names} {m initial : RAM} {s : St} {i j stop : Nat}
  {w : Bytes} {ws : List Bytes} {xs ys : List Raw}

theorem Span.live (h : Span addr m i j ws) : ∀ w ∈ ws, addr w ≠ 0 := by
  induction h with
  | last hd => simpa using hd.live
  | more hd _ ih => simpa using And.intro hd.live ih

private theorem cell (t : Tape m addr i stop (.good (.name w) :: xs)) : Cell addr m i w := by
  have := t.hi
  have := t.endAt
  exact ⟨t.lo, by omega, t.head, t.live⟩

private theorem name_guard (pending : Pending s) (pass : ¬Rejected B.ledger_name s) :
    3000000 ≤ word s := by
  by_cases bad : word s < 3000000
  · exact False.elim (pass ⟨store s 524286 7, .yes (decide_eq_true bad) (.store (.jump .refl)),
      by change 7 ≠ 0; decide, pending.2⟩)
  exact Nat.le_of_not_gt bad

private theorem later (pending : Pending s) (pass : ¬Rejected B.ledger_name s)
    (late : s.regs R.tok ≠ s.regs R.start) :
    3000000 ≤ word s ∧ word s ≠ s.regs R.variableId ∧ Run B.ledger_name s B.next_name s := by
  have ge := name_guard pending pass
  have low := decide_eq_false (Nat.not_lt.mpr ge)
  by_cases found : word s = s.regs R.variableId
  · exact False.elim (pass ⟨store s 524286 8, .no low (.no (decide_eq_false (fun ne => ne found))
      (.yes (decide_eq_true late) (.store (.jump .refl)))), by change 8 ≠ 0; decide, pending.2⟩)
  exact ⟨ge, found, .no low (.yes (decide_eq_true found) .refl)⟩

private theorem close_guard (pending : Pending s) (pass : ¬Rejected B.list_end s) :
    word s = 93 := by
  by_cases eq : word s = 93
  · exact eq
  exact False.elim (pass (.stop pending (.yes (decide_eq_true eq) .refl)))

private theorem move (s : St) (i j : Nat) :
    setReg (setReg s R.tok i) R.tok j = setReg s R.tok j := by
  apply NamedScalar.State.ext
  · funext r
    by_cases eq : r = R.tok <;> simp [setReg, eq]
  · rfl

private theorem comma_run (comma : s.mem (s.regs R.tok + 1) = 44) :
    Run B.next_name s B.ledger_name (setReg s R.tok (s.regs R.tok + 2)) := by
  rw [← move s (s.regs R.tok + 1)]
  exact .assign (.no (decide_eq_false (fun ne => ne comma)) (.assign (.jump .refl)))

/-- The source grammar consumes exactly the indicated prefix on *every*
continuation. In particular the witness does not require `ys` to be clean. -/
def Consumed (xs ys : List Raw) (ws : List Bytes) : Prop :=
  ∃ front : Tokens, xs = front.map Raw.good ++ ys ∧
    ∀ rest, LogicSource.Path (front ++ rest) ws rest

private structure Scanned (addr : Names) (s : St) (stop j : Nat)
    (xs ys : List Raw) (ws : List Bytes) : Prop where
  run : Run B.next_name s B.list_end (setReg s R.tok j)
  tape : Tape s.mem addr j stop (.good .closeList :: ys)
  span : Span addr s.mem (s.regs R.tok) j ws
  legal : ∀ w ∈ ws.tail, addr w ≠ s.regs R.variableId
  names : ∃ front : Tokens, xs = front.map Raw.good ++ ys ∧
    ∀ rest, LogicSource.Names (front ++ rest) ws rest

private theorem scan (d : Dictionary initial addr) (pending : Pending s)
    (tape : Tape s.mem addr (s.regs R.tok) stop (.good (.name w) :: xs))
    (start : s.regs R.start ≤ s.regs R.tok) (pass : ¬Rejected B.next_name s) :
    ∃ j ys ws, Scanned addr s stop j (.good (.name w) :: xs) ys (w :: ws) := by
  generalize count : xs.length = n
  induction n using Nat.strongRecOn generalizing s w xs with
  | ind n ih =>
    by_cases comma : s.mem (s.regs R.tok + 1) = 44
    · obtain ⟨tail, rfl⟩ := tape.tail.mark d (t := .comma) rfl comma
      have step := comma_run comma
      let t := setReg s R.tok (s.regs R.tok + 2)
      have late : t.regs R.tok ≠ t.regs R.start := by
        change s.regs R.tok + 2 ≠ s.regs R.start; omega
      obtain ⟨ge, other, next⟩ := later (s := t) pending (noReject pass step) late
      obtain ⟨v, rest, rfl⟩ := tape.tail.tail.name ge
      have tailTape : Tape t.mem addr (t.regs R.tok) stop (.good (.name v) :: rest) := tape.tail.tail
      have bound : t.regs R.start ≤ t.regs R.tok := Nat.le_add_right_of_le start
      rw [List.length_cons, List.length_cons] at count
      obtain ⟨j, ys, ws, h⟩ := ih rest.length (by omega) (s := t) pending tailTape bound
        (noReject pass (step.trans next)) rfl
      have run := (step.trans next).trans h.run
      rw [show setReg t R.tok j = setReg s R.tok j from move _ _ _] at run
      refine ⟨j, ys, v :: ws, run, h.tape, .more (cell tape) h.span, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | mem
        · exact fun eq => other (tailTape.head.trans eq)
        · exact h.legal u mem
      · obtain ⟨ts, eq, parsed⟩ := h.names
        refine ⟨.name w :: .comma :: ts, ?_, fun rest => .more (parsed rest)⟩
        exact congrArg (fun more => Raw.good (.name w) :: .good .comma :: more) eq
    · have run : Run B.next_name s B.list_end (shift s) :=
        .assign (.yes (decide_eq_true comma) .refl)
      have eq := close_guard (s := shift s) pending (noReject pass run)
      obtain ⟨ys, rfl⟩ := tape.tail.mark d (t := .closeList) rfl eq
      refine ⟨_, ys, [], run, tape.tail, .last (cell tape), by simp, ?_⟩
      exact ⟨[.name w, .closeList], rfl, fun _ => .last⟩

abbrev opened (s : St) := setReg (shift s) R.start (s.regs R.tok + 1)

def mark (s : St) : St :=
  {s with mem := if word s = s.regs R.variableId then Isa.upd s.mem 5004 1 else s.mem}

abbrev scanned (s : St) (j : Nat) := setReg (mark (opened s)) R.tok j

theorem mark_other (s : St) (i : Nat) (ne : i ≠ 5004) : (mark s).mem i = s.mem i := by
  unfold mark
  dsimp only
  split
  · exact ite_eq_right ne
  · rfl

private theorem first (ge : 3000000 ≤ word s) (start : s.regs R.tok = s.regs R.start) :
    Run B.ledger_name s B.next_name (mark s) := by
  refine .no (decide_eq_false (Nat.not_lt.mpr ge)) ?_
  unfold mark
  split
  · rename_i found
    exact .no (decide_eq_false (fun ne => ne found))
      (.no (decide_eq_false (fun ne => ne start)) (.store (.label .refl)))
  · rename_i miss
    exact .yes (decide_eq_true miss) .refl

private theorem found (d : Dictionary initial addr) (live : addr w ≠ 0)
    (head : word (opened s) = addr w) {x : Bytes} (dir : Directive addr s (some x)) :
    (scanned s j).mem 5004 ≠ 0 ↔ s.mem 5004 ≠ 0 ∨ ident x = ident w := by
  change (if word (opened s) = s.regs R.variableId then Isa.upd s.mem 5004 1 else s.mem) 5004 ≠ 0 ↔ _
  rw [head, dir.2, LogicSource.ident_inj (d.id dir.1) (d.id live)]
  by_cases eq : w = x
  · rw [ite_eq_left ((d.inj live dir.1).mpr eq)]
    exact iff_of_true (by change 1 ≠ 0; decide) (.inr eq.symm)
  · rw [ite_eq_right (mt (d.inj live dir.1).mp eq), or_iff_left (Ne.symm eq)]

private theorem forbidden (d : Dictionary initial addr) {x : Bytes}
    (dir : Directive addr s (some x)) (live : ∀ w ∈ ws, addr w ≠ 0)
    (legal : ∀ w ∈ ws, addr w ≠ s.regs R.variableId) : ident x ∉ ws.map ident := by
  intro mem
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp mem
  have same := (LogicSource.ident_inj (d.id (live w hw)) (d.id dir.1)).mp eq
  exact legal w hw ((congrArg addr same).trans dir.2.symm)

structure ReadPath (addr : Names) (s : St) (stop j : Nat) (xs ys : List Raw)
    (ws : List Bytes) : Prop where
  run : Run B.holds s B.list_end (scanned s j)
  tape : Tape (scanned s j).mem addr j stop (.good .closeList :: ys)
  range : (ws = [] ∧ j = s.regs R.tok + 1) ∨
    Span addr (scanned s j).mem (s.regs R.tok + 1) j ws
  consumed : Consumed xs ys ws
  guard : ∀ x, Directive addr s (some x) → ident x ∉ (ws.map ident).tail ∧
    ((scanned s j).mem 5004 ≠ 0 ↔ s.mem 5004 ≠ 0 ∨ ident x ∈ ws.map ident)

theorem ReadPath.parse (path : ReadPath addr s stop j xs ys ws) (rest : Tokens)
    (clean : ys = rest.map Raw.good) : ∃ ts, xs = ts.map Raw.good ∧ LogicSource.Path ts ws rest := by
  obtain ⟨front, eq, parsed⟩ := path.consumed
  exact ⟨front ++ rest, by rw [List.map_append, ← clean, ← eq], parsed rest⟩

private theorem empty_scanned (close : word (opened s) = 93) (ne : 93 ≠ s.regs R.variableId) :
    scanned s (s.regs R.tok + 1) = opened s := by
  have miss : word (opened s) ≠ (opened s).regs R.variableId := close ▸ ne
  unfold scanned mark
  rw [ite_eq_right miss]
  apply NamedScalar.State.ext
  · funext r
    by_cases eq : r = R.tok
    · subst r; rfl
    · exact ite_eq_right eq
  · rfl

/-- Recover a source path from the complete raw prefix actually consumed.
The caller does not need to know where `]` is, or even that it exists. -/
theorem readPath (d : Dictionary initial addr) (pending : Pending s)
    {pick : Option Bytes} (dir : Directive addr s pick)
    (tape : Tape s.mem addr (s.regs R.tok) stop (.good .openList :: xs))
    (pass : ¬Rejected B.holds s) : ∃ j ys ws, ReadPath addr s stop j xs ys ws := by
  by_cases close : word (opened s) = 93
  · have ne : 93 ≠ s.regs R.variableId := by
      cases pick with
      | none => rw [show s.regs R.variableId = 0 from dir]; decide
      | some w => rw [dir.2]; have := (d.bounds dir.1).1; omega
    obtain ⟨ys, rfl⟩ := tape.tail.mark d (t := .closeList) rfl close
    have eq := empty_scanned close ne
    refine ⟨_, ys, [], ?_, ?_, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [eq]; exact .assign (.assign (.yes (decide_eq_true close) .refl))
    · rw [eq]; exact tape.tail
    · exact ⟨[.closeList], rfl, fun _ => .empty⟩
    · rw [eq]; simp [opened, shift, setReg]
  have pre : Run B.holds s B.ledger_name (opened s) :=
    .assign (.assign (.no (decide_eq_false close) (.label .refl)))
  have ge := name_guard (s := opened s) pending (noReject pass pre)
  obtain ⟨w, tail, rfl⟩ := tape.tail.name ge
  have step := pre.trans (first ge rfl)
  have keep := mark_other (opened s)
  have saved : Pending (mark (opened s)) :=
    ⟨(keep _ (by decide)).trans pending.1, (keep _ (by decide)).trans pending.2⟩
  obtain ⟨j, ys, ws, h⟩ := scan d saved (tape.tail.frame fun k lo _ => keep k (by omega))
    (Nat.le_refl _) (noReject pass step)
  refine ⟨j, ys, w :: ws, step.trans h.run, h.tape, .inr h.span, ?_, ?_⟩
  · obtain ⟨ts, clean, names⟩ := h.names
    exact ⟨ts, clean, fun rest => .names (names rest)⟩
  · intro x hx
    have no := forbidden d hx (ws := ws) (fun y hy => h.span.live y (.tail _ hy)) h.legal
    refine ⟨no, ?_⟩
    rw [List.map_cons, List.mem_cons, or_iff_left no]
    exact found d tape.tail.live tape.tail.head hx

end FormLang.Stage2.LogicParserGuest.Climb.Ledger
