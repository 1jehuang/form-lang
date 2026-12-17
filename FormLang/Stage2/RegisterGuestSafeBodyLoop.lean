import FormLang.Stage2.RegisterGuestSafeBodyDispatch

/-! Closing the statement loop. Progress is measured in tape words, not
emitted rows: a label consumes input but does not increase the PC. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base : Nat} {s : St}

private theorem finish (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75536)
    (last : FinishCut) : Guard B.finish s := by
  have := h.budget
  exact last (heap := heap) ⟨h.tape.heap_hi,h.tape.labels,h.code,h.pcLo,small,h.pcAlign,
    h.cursorLo,by omega⟩

/-- Any transition to dispatch starts strictly beyond the previous line
feed. The strict inequality is carried by the frame on every inner edge. -/
private theorem line (h : BodyStart heap stop s) (last : FinishCut)
    (next : Next heap stop (s.regs R.p)) (expr : Expressions heap stop (s.regs R.p)) :
    Guard B.next_line s := by
  have before := Frame.ofStart h
  have := before.pBound
  refine .check (by reg_bounds) ?_
  intro ok
  have lf : s.mem (s.regs R.p) = 10 := Decidable.of_not_not (of_decide_eq_false ok)
  have after := before.step (before.more (by omega))
  let t := setReg (setReg s R.p (s.regs R.p+3)) R.name (s.mem (s.regs R.p+3))
  have moved : Frame heap stop (s.regs R.p) t :=
    { after with moved := show s.regs R.p < s.regs R.p + 3 by omega }
  refine .assign (by reg_bounds) (.skip ⟨trivial,trivial⟩ (.assign (by reg_bounds)
    (.branch (l := .finish) ⟨trivial,trivial⟩ (fun _ => finish moved h.pc_hi last) ?_)))
  intro hit
  exact .skip (by reg_bounds) (dispatch moved h.pc_hi rfl (of_decide_eq_false hit) next expr)

/-- `next_line` is the sole return site for all statement kinds. A row
pointer past the limit takes the actual halt edge, not the induction step. -/
theorem loop {s : St} (last : FinishCut) (eval : ∀ {base}, Next heap stop base → Expressions heap stop base)
    (h : BodyStart heap stop s) : Guard B.next_line s := by
  have next : Next heap stop (s.regs R.p) := by
    intro t fr _
    by_cases small : t.regs R.pc ≤ 75536
    · exact loop last eval (fr.start small)
    · exact fr.full (by omega)
  exact line h last next (eval next)
termination_by stop - s.regs R.p
decreasing_by
  have := fr.moved
  have := fr.hi
  omega

end FormLang.Stage2.RegisterGuest.Safety.Body
