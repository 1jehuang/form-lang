import FormLang.Stage2.RegisterGuestSafeBodyRows

/-! The longest comparison tail writes six rows, including a relative
skip with operand zero and the final symbolic jump. No branch source or
destination value is used as a memory address here. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base : Nat} {s : St}

private theorem inverted (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75792)
    (room : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.inverted s := by
  have out := h.row 7 0 2 0 (by omega) (fun _ => .inl rfl)
  iterate 4 refine .store (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.label (jump out ?_ room next))
  change s.regs R.pc + 4 ≤ 75796
  omega

private theorem branch (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75788)
    (room : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.branch s := by
  have out := h.row 6 (s.regs R.tmp) 0 2 (by omega) (by simp)
  iterate 4 refine .store (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.branch (l := .jump) ⟨trivial,trivial⟩
    (fun _ => jump out ?_ room next) (fun _ => inverted out ?_ room next))
  · change s.regs R.pc + 4 ≤ 75796
    omega
  · change s.regs R.pc + 4 ≤ 75792
    omega

private theorem equality (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75780)
    (room : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.equality s := by
  refine .check ⟨trivial,trivial⟩ ?_
  intro ok
  have temp : s.regs R.tmp < 26 := Nat.lt_of_not_ge (of_decide_eq_false ok)
  have first := h.row 2 (s.regs R.tmp+1) (s.regs R.left) (s.regs R.target) (by omega) (by simp)
  have out := first.row 1 (s.regs R.tmp) (s.regs R.tmp) (s.regs R.tmp+1)
    (by change s.regs R.pc + 4 ≤ 75800; omega) (by simp)
  iterate 8 refine .store (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.label (branch out ?_ room next))
  change s.regs R.pc + 8 ≤ 75788
  omega

private theorem subtract (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (room : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.subtract s := by
  have out := h.row 2 (s.regs R.tmp) (s.regs R.target) (s.regs R.left) (by omega) (by simp)
  have eq := equality out (by change s.regs R.pc + 4 ≤ 75780; omega) room next
  have plain := branch out (by change s.regs R.pc + 4 ≤ 75788; omega) room next
  iterate 4 refine .store (by reg_bounds) ?_
  exact .assign (by reg_bounds) (.branch (l := .equality) ⟨trivial,trivial⟩ (fun _ => eq)
    (fun _ => .branch (l := .branch) ⟨trivial,trivial⟩ (fun _ => plain) (fun _ => .label eq)))

private theorem swap (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (room : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.swap s := by
  iterate 3 refine .assign trivial ?_
  exact .label (subtract h small room next)

/-- The real keyword check proves that the tape has one further cell.
The zero sentinel cannot equal the interned `goto` keyword. -/
theorem test (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (next : Next heap stop base) : Guard B.test s := by
  have := h.pBound
  refine .check (by reg_bounds) ?_
  intro ok
  have tag : s.mem (s.regs R.p) = s.mem 1500006 := Decidable.of_not_not (of_decide_eq_false ok)
  have room := h.more (tag ▸ h.tape.goto_ne)
  have flipped := swap h small room next
  refine .skip (by reg_bounds) (.skip ⟨trivial,trivial⟩ ?_)
  exact .branch (l := .swap) ⟨trivial,trivial⟩ (fun _ => flipped) (fun _ =>
    .branch (l := .subtract) ⟨trivial,trivial⟩ (fun _ => subtract h small room next)
      (fun _ => .label flipped))

private theorem right (h : Frame heap stop base s) (rhs : ExprCut heap stop base 4) :
    Guard B.right s :=
  .assign trivial (.jump (l := .expression) (rhs h rfl))

private theorem equals (h : Frame heap stop base s) (small : s.regs R.cmp ≤ 62)
    (rhs : ExprCut heap stop base 4) : Guard B.equals s := by
  have := h.pBound
  refine .check (by reg_bounds) ?_
  intro ok
  have tag : s.mem (s.regs R.p) = 61 := Decidable.of_not_not (of_decide_eq_false ok)
  exact .skip (by reg_bounds) (.assign (by reg_bounds) (.assign (by reg_bounds)
    (.label (right (h.step (h.more (by omega))) rhs))))

private theorem order (h : Frame heap stop base s) (small : s.regs R.cmp ≤ 62)
    (rhs : ExprCut heap stop base 4) : Guard B.order s := by
  have := h.pBound
  exact .branch (l := .right) (by reg_bounds) (fun _ => right h rhs)
    (fun _ => .label (equals h small rhs))

/-- `cmp` is only added to after comparing it to one of the four
operator tags. A past-the-end read is never needed on a rejected tag. -/
theorem comparison (h : Frame heap stop base s) (rhs : ExprCut heap stop base 4) :
    Guard B.comparison s := by
  have := h.pBound
  let t := setReg (setReg (setReg s R.target (s.regs R.left)) R.cmp (s.mem (s.regs R.p)))
    R.p (s.regs R.p+3)
  have valid (nz : s.mem (s.regs R.p) ≠ 0) : Frame heap stop base t := h.step (h.more nz)
  refine .assign trivial (.assign (by reg_bounds) (.assign (by reg_bounds) ?_))
  refine .branch (l := .equals) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro ok
    have tag : s.mem (s.regs R.p) = 33 := of_decide_eq_true ok
    exact equals (valid (by omega)) (by change s.mem (s.regs R.p) ≤ 62; omega) rhs
  refine .branch (l := .equals) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro ok
    have tag : s.mem (s.regs R.p) = 61 := of_decide_eq_true ok
    exact equals (valid (by omega)) (by change s.mem (s.regs R.p) ≤ 62; omega) rhs
  refine .branch (l := .order) ⟨trivial,trivial⟩ ?_ (fun _ => .check ⟨trivial,trivial⟩ ?_)
  · intro ok
    have tag : s.mem (s.regs R.p) = 60 := of_decide_eq_true ok
    exact order (valid (by omega)) (by change s.mem (s.regs R.p) ≤ 62; omega) rhs
  intro ok
  have tag : s.mem (s.regs R.p) = 62 := Decidable.of_not_not (of_decide_eq_false ok)
  exact .label (order (valid (by omega)) (by change s.mem (s.regs R.p) ≤ 62; omega) rhs)

end FormLang.Stage2.RegisterGuest.Safety.Body
