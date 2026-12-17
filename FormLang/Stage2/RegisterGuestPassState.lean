import FormLang.Stage2.RegisterGuestPassGuards

/-!
# Declaration loop invariant

A read-only suffix of the token tape, the two cells that publish results,
all keyword tags and every label field survive each successful binding.
The next token may be a spelling already installed by a previous step.
-/
namespace FormLang.Stage2.RegisterGuest.Pass
open NamedParse (Bytes Names Token Identifier)
open NamedControl (Marked MarkedRow)

structure Fields (d : Dict) (ns vs : Names) (ts : MarkedRow) (p : Nat) (m : Nat → Nat) : Prop where
  symbols : Symbols d ns vs m
  labels : ∀ x, d x ≠ 0 → m (d x + 4) = 0
  keys : Keys d m
  split : m 524285 = 0
  total : m 524287 = 0
  tape : Tape d m p ts
  stop : m (p + 3*ts.length) = 0
  room : p + 3*ts.length < 2000000

/-- For the second list, skip the complete first list and then its LF
    and the contextual `vectors` keyword. -/
def position (vec : Bool) (base xs : Names) :=
  1500015 + (if vec then 3*(base.length+2) else 0) + 3*xs.length

structure Loop (d : Dict) (vec : Bool) (base xs : Names) (ts : MarkedRow) (s : St) : Prop where
  fields : Fields d (scalars vec base xs) (groups vec xs) ts (s.regs R.p) s.mem
  p : s.regs R.p = position vec base xs
  count : s.regs R.count = (scalars vec base xs).length
  vector : vec = true → s.regs R.target = xs.length ∧ s.regs R.pc = 10000 ∧ s.regs R.cursor = 1048576

variable {d : Dict} {vec : Bool} {ns vs base xs : Names} {ts : MarkedRow} {t : Marked}
  {p : Nat} {m : Nat → Nat} {s : St} {x : Bytes} {g : Bool}

theorem Fields.tail (h : Fields d ns vs (t :: ts) p m) : Fields d ns vs ts (p+3) m := by
  have last : p+3 + 3*ts.length = p + 3*(t :: ts).length := by rw [List.length_cons]; omega
  exact ⟨h.symbols, h.labels, h.keys, h.split, h.total, h.tape.2,
    by rw [last, h.stop], by rw [last]; exact h.room⟩

theorem Fields.install (h : Fields d (scalars vec base xs) (groups vec xs) ts p m)
    (ok : Valid vec base (xs ++ [x])) (hit : d x ≠ 0) :
    Fields d (scalars vec base (xs ++ [x])) (groups vec (xs ++ [x])) ts p
      (Isa.upd m (d x+3) (value vec xs.length)) := by
  have low := (h.symbols.bounds _ hit).1
  have same (i : Nat) (lt : i < 2000000) :
      Isa.upd m (d x+3) (value vec xs.length) i = m i := ite_eq_right (by omega)
  refine ⟨add_symbol h.symbols ok hit, ?_,
    h.keys.transport (.refl _) (fun i _ hi => same i (by omega)),
    (same _ (by decide)).trans h.split, (same _ (by decide)).trans h.total,
    h.tape.frame (fun i _ hi => same i (Nat.lt_trans hi h.room)),
    (same _ h.room).trans h.stop, h.room⟩
  intro y present
  have a := h.symbols.aligned _ hit
  have b := h.symbols.aligned _ present
  rw [Isa.upd, ite_eq_right (show d y + 4 ≠ d x + 3 by omega)]
  exact h.labels _ present

theorem Loop.index (h : Loop d vec base xs ts s) : s.regs (counter vec) = xs.length := by
  cases vec
  · exact h.count
  · exact (h.vector rfl).1

theorem Loop.valid (h : Loop d vec base xs ts s) : Valid vec base xs :=
  valid_symbols h.fields.symbols

private theorem Loop.name_guard (h : Loop d vec base xs ((.name x,g) :: ts) s) (id : Identifier x) :
    Guard vec s ↔ Valid vec base (xs ++ [x]) := by
  have syms := h.fields.symbols
  have keys := h.fields.keys
  obtain ⟨code, present⟩ := h.fields.tape.1.name
  have low := (syms.bounds _ present).1
  rw [Valid.snoc]
  simp only [Guard, code, low, keys.registers, keys.ifKey, keys.gotoKey, ne_eq, syms.name_eq present,
    syms.home _ present, h.index, h.valid, NamedParse.Register, id, true_and, and_assoc]

/-- For every nonbreak token, all machine comparisons taken together are
    exactly the test that the growing bank is still valid. -/
theorem Loop.guard (h : Loop d vec base xs (t :: ts) s) (lex : Lexeme t.1) :
    s.mem (s.regs R.p) ≠ 10 ∧
      (Guard vec s ↔ ∃ x, t.1 = .name x ∧ Valid vec base (xs ++ [x])) := by
  rcases t with ⟨t,g⟩
  cases t with
  | name x =>
    obtain ⟨code, hit⟩ := h.fields.tape.1.name
    have low := (h.fields.symbols.bounds _ hit).1
    refine ⟨by omega, ?_⟩
    simpa using h.name_guard lex
  | lit =>
    have code : s.mem (s.regs R.p) = 1 := h.fields.tape.1.code
    simp [Guard, code]
  | sym c =>
    have code : s.mem (s.regs R.p) = c := h.fields.tape.1.code
    have ok : 32 < c ∧ c ≤ 127 := h.fields.tape.1.ok
    simp [Guard, code, show c ≠ 10 by omega, show ¬2000000 ≤ c by omega]
  | eol => exact False.elim lex

theorem Loop.advance (h : Loop d vec base xs (t :: ts) s) (pass : Guard vec s)
    (name : t.1 = .name x) (ok : Valid vec base (xs ++ [x])) :
    ∃ u, Run (start vec) s (start vec) u ∧ Loop d vec base (xs ++ [x]) ts u := by
  have c := h.fields.tape.1
  have hit : d x ≠ 0 := by have := c.ok; rw [name] at this; exact this
  have code : s.mem (s.regs R.p) = d x := by rw [c.code, name]; rfl
  have run := add_run pass
  rw [code, h.index] at run
  refine ⟨_, run, h.fields.tail.install ok hit, ?_, ?_, ?_⟩
  · change s.regs R.p + 3 = _
    rw [h.p, position, position, List.length_append, List.length_singleton]; omega
  · cases vec
    · change xs.length + 1 = (xs ++ [x]).length
      rw [List.length_append, List.length_singleton]
    · exact h.count
  · intro on
    subst vec
    refine ⟨?_, (h.vector rfl).2⟩
    change xs.length + 1 = (xs ++ [x]).length
    rw [List.length_append, List.length_singleton]

theorem Loop.exit (h : Loop d vec base xs (lf :: ts) s) :
    ∃ u, Run (start vec) s (finish vec) u ∧ Loop d vec base xs (lf :: ts) u :=
  ⟨_, exit_run vec h.fields.tape.1.code, h.fields, h.p, h.count, fun on => h.vector on⟩

end FormLang.Stage2.RegisterGuest.Pass
