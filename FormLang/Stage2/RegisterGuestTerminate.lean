import FormLang.Stage2.RegisterGuestRows

/-! Terminate the token tape exactly as `parse` does. Only the tag cell
of the terminator is defined. The gap cell after a synthesized LF is zero,
and the unused third cell of that LF need not have been initialized. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (MarkedRow)

namespace Lexer

private def finish (s : St) (dirty : Bool) : St :=
  let p := s.regs R.cursor
  let t := if dirty then setReg (store (store s p 10) (p+1) 0) R.cursor (p+3) else s
  setReg (store t (t.regs R.cursor) 0) R.p 1500012

variable {s : St} {dirty : Bool}

private theorem path (line : Line dirty s) : Run B.parse s B.declaration (finish s dirty) := by
  cases dirty with
  | false =>
    have eq : s.regs R.cursor = s.regs R.start := Eq.symm line
    exact Run.yes (l := .terminated) (decide_eq_true eq) (Run.store (Run.assign Run.refl))
  | true =>
    have ne : s.regs R.cursor ≠ s.regs R.start := Nat.ne_of_gt line
    exact Run.no (decide_eq_false ne) (Run.store (Run.store (Run.assign
      (Run.label (Run.store (Run.assign Run.refl))))))

private theorem same (s : St) (dirty : Bool) (i : Nat)
    (away : i < s.regs R.cursor ∨ s.regs R.cursor + 3 < i) :
    (finish s dirty).mem i = s.mem i := by
  cases dirty
  · change Isa.upd s.mem (s.regs R.cursor) 0 i = _
    exact ite_eq_right (by omega)
  · let a := s.regs R.cursor
    change Isa.upd (Isa.upd (Isa.upd s.mem a 10) (a+1) 0) (a+3) 0 i = _
    rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega),
      Isa.upd,ite_eq_right (by omega)]

private theorem append (s : St) (dirty : Bool) (d : Dict) :
    Tape d (finish s dirty).mem (s.regs R.cursor) (if dirty then [lf] else []) := by
  cases dirty with
  | false => trivial
  | true =>
    refine ⟨⟨?_,?_,(fun _ h => by cases h),trivial⟩,trivial⟩
    · let a := s.regs R.cursor
      change Isa.upd (Isa.upd (Isa.upd s.mem a 10) (a+1) 0) (a+3) 0 a = 10
      simp
    · let a := s.regs R.cursor
      change Isa.upd (Isa.upd (Isa.upd s.mem a 10) (a+1) 0) (a+3) 0 (a+1) = 0
      simp

private theorem atEnd (s : St) (dirty : Bool) :
    (finish s dirty).mem ((finish s dirty).regs R.cursor) = 0 := by
  cases dirty
  · exact ite_eq_left (Eq.refl (s.regs R.cursor))
  · exact ite_eq_left (Eq.refl (s.regs R.cursor + 3))

theorem terminate {d : Dict} {ts : MarkedRow} (h : Scanned d ts s) :
    ∃ t, Run B.parse s B.declaration t ∧ ReadyRows d (NamedControl.rows ts) t := by
  let b := trailing false ts
  let t := finish s b
  have cursor : t.regs R.cursor = s.regs R.cursor + 3 * (if b then [lf] else []).length := by
    unfold t; cases b <;> rfl
  have heap : t.regs R.heap = s.regs R.heap := by unfold t; cases b <;> rfl
  have lo : 1500012 ≤ s.regs R.cursor := by rw [h.cursor]; omega
  have hi := h.room
  have low (i) (lt : i < s.regs R.cursor) : t.mem i = s.mem i := same _ _ i (.inl lt)
  refine ⟨t,path h.line,?_,by rw [heap]; exact h.heap,
    h.keys.transport (.refl _) (fun i _ lt => low i (by omega)),
    (low _ (by omega)).trans h.split,(low _ (by omega)).trans h.total,?_,?_,?_,?_,atEnd _ _⟩
  · rw [heap]
    exact h.table.frame fun i big _ => same _ _ i (.inr (by omega))
  · unfold t; cases b <;> rfl
  · rw [← rows,List.length_append,cursor,h.cursor,Nat.mul_add,Nat.add_assoc]
  · rw [cursor]; cases b <;> simp <;> omega
  · rw [← rows]
    apply Tape.append (h.tape.frame fun i _ lt => low i (by rw [h.cursor]; exact lt))
    rw [← h.cursor]
    exact append _ _ _

end Lexer
end FormLang.Stage2.RegisterGuest
