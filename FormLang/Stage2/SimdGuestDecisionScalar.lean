import FormLang.Stage2.SimdGuestFrame

/-!
# Slot 37: deciding the scalar path

On arbitrary memory, check exactly the scalar reservation and row fields.
The scan rejects the vector marker, not all words outside the 32-bit range:
the latter check belongs to `copy`. Success stops before `emit` writes.
-/
namespace FormLang.Stage2.SimdGuest.Decision

namespace ScalarCheck

private def arithmetic (w a b : Nat) : Option (Nat × Nat × Nat) :=
  if a > 26 then none else if b > 26 then none else some (w, a, b)

private def memory (w a b : Nat) : Option (Nat × Nat × Nat) :=
  if w ≠ 3 then none else if a > 26 then none else if b ≠ 0 then none else some (w, a, b)

private def jump (w pc d a b : Nat) : Option (Nat × Nat × Nat) :=
  if b ≠ 0 then none
  else if a > 16384 then none
  else if d = 1 then
    if a > pc then none else some (w, pc - a, b)
  else if d ≠ 0 then none else some (w, pc + a, b)

private def fields (w pc op d a b : Nat) : Option (Nat × Nat × Nat) :=
  if d > 26 then none
  else if op = 0 then
    if b ≠ 0 then none else some (w, a, b)
  else if op = 2 then
    if w ≠ 4 then none else arithmetic w a b
  else if op = 3 then memory w a b
  else if op = 4 then memory w a b
  else if w ≠ 1 then none
  else if op = 7 then jump w pc d a b
  else if op ≠ 6 then arithmetic w a b
  else if a ≠ 0 then none
  else if b > 16384 then none else some (w, a, pc + b)

end ScalarCheck

/-- The width and pending operands at `emit`, or refusal. The caller at
`read` routes opcode 5 to `vector`, but this check models `scalar` itself. -/
def scalarCheck (m : Nat → Nat) (pc table rv stop op d a b : Nat) : Option (Nat × Nat × Nat) :=
  if op > 7 then none else
  let w := m (table + pc + 1) - m (table + pc)
  if w = 0 then none
  else if w > 8 then none
  else if rv + w > stop then none
  else if ∀ k < w, m (rv + k) ≠ 301990003 then ScalarCheck.fields w pc op d a b
  else none

namespace ScalarCheck

variable {s t u : St} {p q : Cursor} {w : Nat} {x y : Option (Nat × Nat × Nat)}

/-- Keep the original state `s` fixed while moving the entry cursor and state
through both the accepting and the refusing continuations. -/
private def Outcome (s : St) (p : Cursor) (t : St) (x : Option (Nat × Nat × Nat)) : Prop :=
  match x with
  | none => ∃ u, Run p t B.halt u ∧ u.mem = s.mem
  | some (w, a, b) => 0 < w ∧ s.regs R.rv + w ≤ s.regs R.end ∧
    ∃ u, Run p t B.emit u ∧ u.mem = s.mem ∧ u.regs R.rv = s.regs R.rv + w ∧
      u.regs R.a = a ∧ u.regs R.b = b ∧
      ∀ r, r ≠ R.rv → r ≠ R.a → r ≠ R.b → r ≠ R.width → r ≠ R.i → u.regs r = s.regs r

private theorem Outcome.prepend (head : Run p t q u) (tail : Outcome s q u x) :
    Outcome s p t x := by
  rcases x with _ | ⟨w, a, b⟩
  · obtain ⟨v, run, mem⟩ := tail
    exact ⟨v, head.trans run, mem⟩
  · obtain ⟨pos, room, v, run, frame⟩ := tail
    exact ⟨pos, room, v, head.trans run, frame⟩

variable {test : NamedControl.Test 22} {c : Prop} [Decidable c]

private theorem Outcome.check (cmp : test.holds t = decide c) (mem : t.mem = s.mem)
    (pass : ¬ c → Outcome s p t x) :
    Outcome s (.branch test Label.halt.bytes :: p) t (if c then none else x) := by
  split
  next hit => exact ⟨_, .yes (cmp.trans (decide_eq_true hit)) .refl, mem⟩
  next miss => exact .prepend (.no (cmp.trans (decide_eq_false miss)) .refl) (pass miss)

private theorem Outcome.branch {l : Label} (cmp : test.holds t = decide c)
    (yes : Outcome s l.cursor t x) (no : Outcome s p t y) :
    Outcome s (.branch test l.bytes :: p) t (if c then x else y) := by
  split
  next hit => exact .prepend (.yes (cmp.trans (decide_eq_true hit)) .refl) yes
  next miss => exact .prepend (.no (cmp.trans (decide_eq_false miss)) .refl) no

private def scan (s : St) (w k : Nat) := setReg (setReg s R.width w) R.i k

private def advanced (s : St) (w : Nat) := setReg (scan s w w) R.rv (s.regs R.rv + w)

private def Fits (s : St) (w : Nat) := 0 < w ∧ s.regs R.rv + w ≤ s.regs R.end

private theorem keep (h : Fits s w) :
    Outcome s (.jump Label.emit.bytes :: p) (advanced s w) (some (w, s.regs R.a, s.regs R.b)) := by
  refine ⟨h.1, h.2, _, .jump .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro r rv _ _ width i
  simp [advanced, scan, setReg, rv, width, i]

private theorem writeA (h : Fits s w) (a : Nat) :
    Outcome s (.jump Label.emit.bytes :: p) (setReg (advanced s w) R.a a)
      (some (w, a, s.regs R.b)) := by
  refine ⟨h.1, h.2, _, .jump .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro r rv ha _ width i
  simp [advanced, scan, setReg, rv, ha, width, i]

private theorem writeB (h : Fits s w) (b : Nat) :
    Outcome s (.jump Label.emit.bytes :: p) (setReg (advanced s w) R.b b)
      (some (w, s.regs R.a, b)) := by
  refine ⟨h.1, h.2, _, .jump .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro r rv _ hb width i
  simp [advanced, scan, setReg, rv, hb, width, i]

private theorem arithmetic_path (h : Fits s w) :
    Outcome s B.arithmetic (advanced s w) (arithmetic w (s.regs R.a) (s.regs R.b)) := by
  exact .check rfl rfl fun _ => .check rfl rfl fun _ => keep h

private theorem memory_path (h : Fits s w) :
    Outcome s B.memory (advanced s w) (memory w (s.regs R.a) (s.regs R.b)) := by
  refine .check rfl rfl fun _ => ?_
  exact .check rfl rfl fun _ => .check rfl rfl fun _ => keep h

private theorem jump_path (h : Fits s w) :
    Outcome s B.jump (advanced s w)
      (jump w (s.regs R.pc) (s.regs R.d) (s.regs R.a) (s.regs R.b)) := by
  refine .check rfl rfl fun _ => .check rfl rfl fun _ => ?_
  refine .branch (l := .backward) rfl ?_ ?_
  · exact .check rfl rfl fun _ => .prepend (.assign .refl) (writeA h (s.regs R.pc - s.regs R.a))
  · exact .check rfl rfl fun _ => .prepend (.assign .refl) (writeA h (s.regs R.pc + s.regs R.a))

private theorem fields_path (h : Fits s w) :
    Outcome s B.scalar_done (scan s w w)
      (fields w (s.regs R.pc) (s.regs R.op) (s.regs R.d) (s.regs R.a) (s.regs R.b)) := by
  refine .prepend (.assign .refl) (.check rfl rfl fun _ => ?_)
  refine .branch (l := .literal) rfl (.check rfl rfl fun _ => keep h) ?_
  refine .branch (l := .subtract) rfl (.check rfl rfl fun _ =>
    .prepend (.label .refl) (arithmetic_path h)) ?_
  refine .branch (l := .memory) rfl (memory_path h) ?_
  refine .branch (l := .memory) rfl (memory_path h) ?_
  refine .check rfl rfl fun _ => .branch (l := .jump) rfl (jump_path h) ?_
  refine .branch (l := .arithmetic) rfl (arithmetic_path h) ?_
  exact .check rfl rfl fun _ => .check rfl rfl fun _ =>
    .prepend (.assign .refl) (writeB h (s.regs R.pc + s.regs R.b))

private theorem increment (s : St) (w k : Nat) :
    setReg (scan s w k) R.i (k + 1) = scan s w (k + 1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.i <;> simp [scan, setReg, h]

/-- The post-tested loop either stops on the first marker, or extends the
clean prefix until it covers all `w` words and takes the given continuation. -/
private theorem words_path (k : Nat) (hk : k < w)
    (seen : ∀ j < k, s.mem (s.regs R.rv + j) ≠ 301990003)
    (done : Outcome s B.scalar_done (scan s w w) x) :
    Outcome s B.scalar_words (scan s w k)
      (if ∀ j < w, s.mem (s.regs R.rv + j) ≠ 301990003 then x else none) := by
  by_cases marker : s.mem (s.regs R.rv + k) = 301990003
  · rw [ite_eq_right (fun clean => clean k hk marker)]
    exact ⟨_, .yes (decide_eq_true marker) .refl, rfl⟩
  have clean : ∀ j < k + 1, s.mem (s.regs R.rv + j) ≠ 301990003 := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · exact seen j lt
    · exact marker
  refine .prepend (.no (decide_eq_false marker) (.assign .refl)) ?_
  change Outcome s _ (setReg (scan s w k) R.i (k + 1)) _
  rw [increment]
  by_cases more : k + 1 < w
  · exact .prepend (.yes (decide_eq_true more) .refl) (words_path (k + 1) more clean done)
  · refine .prepend (.no (decide_eq_false more) .refl) ?_
    have last : k + 1 = w := Nat.le_antisymm hk (Nat.le_of_not_lt more)
    rw [last] at clean ⊢
    rw [ite_eq_left clean]
    exact done
termination_by w - k

end ScalarCheck

/-- Unconditional scalar decision in the resolved program. Neither outcome
writes memory. On success the payload cursor advances inside its bound, with
only the two pending operands and the loop temporaries also allowed to change. -/
theorem scalar_path (s : St) :
    match scalarCheck s.mem (s.regs R.pc) (s.regs R.table) (s.regs R.rv) (s.regs R.end)
        (s.regs R.op) (s.regs R.d) (s.regs R.a) (s.regs R.b) with
    | none => ∃ t, Run B.scalar s B.halt t ∧ t.mem = s.mem
    | some (w, a, b) => 0 < w ∧ s.regs R.rv + w ≤ s.regs R.end ∧
      ∃ t, Run B.scalar s B.emit t ∧ t.mem = s.mem ∧ t.regs R.rv = s.regs R.rv + w ∧
        t.regs R.a = a ∧ t.regs R.b = b ∧
        ∀ r, r ≠ R.rv → r ≠ R.a → r ≠ R.b → r ≠ R.width → r ≠ R.i → t.regs r = s.regs r := by
  change ScalarCheck.Outcome s B.scalar s (scalarCheck s.mem (s.regs R.pc) (s.regs R.table)
    (s.regs R.rv) (s.regs R.end) (s.regs R.op) (s.regs R.d) (s.regs R.a) (s.regs R.b))
  refine .check rfl rfl fun _ => .prepend (.assign .refl) ?_
  refine .check rfl rfl fun ne => .check rfl rfl fun _ => .check rfl rfl fun room => ?_
  refine .prepend (.assign (.label .refl)) ?_
  exact ScalarCheck.words_path 0 (Nat.pos_of_ne_zero ne) (by simp)
    (ScalarCheck.fields_path ⟨Nat.pos_of_ne_zero ne, Nat.le_of_not_lt room⟩)

end FormLang.Stage2.SimdGuest.Decision
